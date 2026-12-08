"""Compare Lean kernel replay on four fixed B02 witnesses using the same input."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time


SAMPLES = {
    "04": {7: (138, [136, 271, 406, 541]), 8: (131, [131, 262, 393, 524])},
    "09": {17: (99, [146, 241, 425]), 18: (117, [145, 231, 416])},
}
COMPLETE = Path("FivePointMonotone/Solutions/Orders/B02/Complete")
HEADER = """import FivePointMonotone.Solutions.Orders.B02.PackedCases
import FivePointMonotone.Verification.TaskAudit

open FivePointMonotone.OrderCertificate
open FivePointMonotone.Solutions.Orders.Batches.Packed
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
"""


def sample_source(packet, witness, candidate):
    pattern = (
        rf"^geometric_case \w+ from batch{packet}Witnesses {witness} bits (\d+) "
        r"(.+?) cuts \[([0-9, ]+)\](.*)$"
    )
    matches = [match for path in COMPLETE.glob(f"P{packet}G*.lean")
               for match in re.finditer(pattern, path.read_text(encoding="utf8"), re.M)]
    if len(matches) != 1:
        raise ValueError(f"Expected one established proof for packet {packet}, index {witness}")
    width, check, cuts, suffix = matches[0].groups()
    if candidate:
        width, checkpoints = SAMPLES[packet][witness]
        cuts = ", ".join(str(i) for i in checkpoints)
    return HEADER + f"""
geometric_case result from batch{packet}Witnesses {witness} bits {width} {check} cuts [{cuts}]{suffix}
def Expected : Prop := PositiveResidual batch{packet}Witnesses[{witness}]!
theorem accepted : Expected := result
#audit_task accepted : Expected
"""


def resident_kib(roots):
    """Sample the summed RSS of the live Lean command trees."""
    table = subprocess.check_output(["ps", "-eo", "pid=,ppid=,rss="], text=True)
    rows = [tuple(map(int, line.split())) for line in table.splitlines()]
    tree = set(roots)
    while True:
        more = {pid for pid, parent, _ in rows if parent in tree}
        if more <= tree:
            break
        tree.update(more)
    return sum(rss for pid, _, rss in rows if pid in tree)


def measure(paths, parallel):
    start = time.monotonic()
    peak = 0
    proof_seconds = {}
    sizes = {}
    for offset in range(0, len(paths), parallel):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            processes = {}
            for source in paths[offset:offset + parallel]:
                target = folder / f"{source.stem}.olean"
                log = folder / f"{source.stem}.log"
                with log.open("w", encoding="utf8") as out:
                    process = subprocess.Popen([
                        "lake", "env", "lean", f"--root={source.parent}", "-o", str(target), str(source),
                    ], stdout=out, stderr=subprocess.STDOUT)
                processes[process] = (source.stem, target, log, time.monotonic())
            while processes:
                peak = max(peak, resident_kib(process.pid for process in processes))
                for process, (name, target, log, launched) in list(processes.items()):
                    code = process.poll()
                    if code is None:
                        continue
                    proof_seconds[name] = round(time.monotonic() - launched, 2)
                    del processes[process]
                    output = log.read_text(encoding="utf8")
                    if code or "Verified task type and transitive axioms for accepted." not in output:
                        print(output, flush=True)
                        raise RuntimeError(f"Lean audit failed for {name}: {code}")
                    sizes[name] = target.stat().st_size
                if processes:
                    time.sleep(0.2)
    return {
        "wall_seconds": round(time.monotonic() - start, 2),
        "peak_tree_rss_kib": peak,
        "witness_seconds": proof_seconds,
        "olean_bytes": sizes,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packet", choices=SAMPLES, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        warm = root / "Warm.lean"
        warm.write_text(HEADER, encoding="utf8")
        subprocess.run(["lake", "env", "lean", str(warm)], check=True)
        paths = {}
        for variant in ("original", "candidate"):
            paths[variant] = []
            for witness in SAMPLES[args.packet]:
                path = root / f"Proof{variant.capitalize()}{witness}.lean"
                path.write_text(sample_source(args.packet, witness, variant == "candidate"), encoding="utf8")
                paths[variant].append(path)
        variants = list(paths)
        if args.packet == "04":
            variants.reverse()
        for variant in variants:
            print(json.dumps({"packet": args.packet, "variant": variant, "workers": 1,
                              **measure(paths[variant], 1)}), flush=True)
        print(json.dumps({"packet": args.packet, "variant": "candidate", "workers": 2,
                          **measure(paths["candidate"], 2)}), flush=True)


if __name__ == "__main__":
    main()
