"""Replay and audit one full, fixed B02 packet and record proof timings."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time


ORDER = Path("FivePointMonotone/Solutions/Orders/B02")
COMPLETE = ORDER / "Complete"
LIB = Path(".lake/build/lib/lean")
DTQ = "e7773be2f98d47e554f214d7bfa454dcd123859f"
CASE = re.compile(
    r"^(geometric_case \w+ from batch(\d{2})Witnesses (\d+) bits )(\d+)"
    r"( .*? cuts \[)([\d, ]*)(\].*)$", re.M,
)


def candidate_sources(packet, shards):
    records = json.loads(Path(f"Tasks/B02-{packet}.json").read_text(encoding="utf8"))
    dtq_parameters = {}
    if packet == "09":
        source = subprocess.check_output(
            ["git", "show", f"{DTQ}:{ORDER.as_posix()}/Ordinary/Fixed09.lean"],
            text=True, encoding="utf8",
        )
        dtq_parameters = {int(m[3]): (m[4], m[6]) for m in CASE.finditer(source)}

    changed = set()

    def configure(match):
        if match[2] != packet:
            raise ValueError(f"Unexpected packet in {match[0]}")
        witness = int(match[3])
        witness_data = records[witness]
        if packet == "09" and witness in dtq_parameters:
            if witness_data["model"].get("fixed") is None or witness_data["model"].get("strong") is not None:
                raise ValueError(f"Unexpected model at index {witness}")
            width, checkpoints = dtq_parameters[witness]
        elif packet == "04" and witness_data["model"].get("strong") is not None:
            size = len(witness_data["multipliers"])
            segments = (size + 135) // 136
            step, extra = divmod(size, segments)
            width = match[4]
            checkpoints = ", ".join(str(i * step + min(i, extra)) for i in range(1, segments + 1))
            if len(checkpoints.split(",")) >= len(match[6].split(",")):
                return match[0]
        else:
            return match[0]
        if (width, checkpoints) == (match[4], match[6]):
            return match[0]
        changed.add(witness)
        return match[1] + width + match[5] + checkpoints + match[7]

    for path in shards:
        source = path.read_text(encoding="utf8")
        new_source = CASE.sub(configure, source)
        if source != new_source:
            path.write_text(new_source, encoding="utf8")

    if not changed:
        raise ValueError(f"No changes to packet {packet}")
    print(json.dumps({"changed_witness_indices": sorted(changed)}), flush=True)


def timed(command, timing_file):
    subprocess.run(
        ["/usr/bin/time", "-f", "%e %M", "-o", str(timing_file), *command],
        check=True,
    )
    elapsed, rss = timing_file.read_text().split()
    return {"wall_seconds": float(elapsed), "max_rss_kib": int(rss)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packet", choices=("04", "09"), required=True)
    parser.add_argument("--variant", choices=("original", "candidate"), required=True)
    args = parser.parse_args()
    packet = args.packet
    shards = sorted(COMPLETE.glob(f"P{packet}G*.lean"))
    if len(shards) != 7:
        raise ValueError(f"Expected seven geometry modules for {packet}")
    if args.variant == "candidate":
        candidate_sources(packet, shards)
    modules = [ORDER / "Plain" / f"Batch{packet}.lean", *shards, COMPLETE / f"P{packet}.lean"]
    measurements = {}

    with tempfile.TemporaryDirectory() as folder:
        timing_file = Path(folder) / "timing"
        audit = Path(folder) / "PacketAudit.lean"
        audit.write_text(f"""
import FivePointMonotone.Solutions.Orders.B02.Complete.P{packet}
import FivePointMonotone.Verification.TaskAudit
open FivePointMonotone.OrderCertificate
def Expected : Prop := ThreeFactorPacket batch{packet}Witnesses
#audit_task FivePointMonotone.Solutions.Orders.B02.Complete.packet{packet} : Expected
#print axioms FivePointMonotone.Solutions.Orders.B02.Complete.packet{packet}
""", encoding="utf8")
        started = time.monotonic()
        for source in modules:
            print(f"Compiling {source.as_posix()}", flush=True)
            target = LIB / source.with_suffix(".olean")
            measurements[source.stem] = timed(
                ["lake", "env", "lean", "-o", str(target), str(source)], timing_file,
            )
            print(json.dumps({source.stem: measurements[source.stem]}), flush=True)
        measurements["audit"] = timed(["lake", "env", "lean", str(audit)], timing_file)
        print(json.dumps({
            "packet": packet,
            "variant": args.variant,
            "full_packet_wall_seconds": round(time.monotonic() - started, 2),
            "max_rss_kib": max(x["max_rss_kib"] for x in measurements.values()),
            "modules": measurements,
        }), flush=True)


if __name__ == "__main__":
    main()
