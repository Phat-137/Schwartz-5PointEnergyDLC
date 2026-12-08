"""Compare the changed P09 modules on one Runner and stage the proven winners."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from benchmark_b02_packets import COMPLETE, LIB, candidate_sources, timed


def compare(output):
    source_paths = sorted(COMPLETE.glob("P09G*.lean"))
    selected = []
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        variants = [Path(shutil.copyfile(path, temp / path.name)) for path in source_paths]
        candidate_sources("09", variants)

        for source, variant in zip(source_paths, variants, strict=True):
            original = source.read_bytes()
            candidate = variant.read_bytes()
            if original == candidate:
                continue
            measurements = {"original": [], "candidate": []}
            # Reverse the order in the second pair to balance run order.
            for iteration, order in enumerate((("original", "candidate"), ("candidate", "original")), 1):
                for kind in order:
                    source.write_bytes(original if kind == "original" else candidate)
                    folder = temp / source.stem / kind / str(iteration)
                    folder.mkdir(parents=True)
                    target = folder / source.with_suffix(".olean").name
                    print(f"Compiling {source.stem} {kind} pair {iteration}", flush=True)
                    stat = timed(["lake", "env", "lean", "-o", str(target), str(source)], temp / "time")
                    measurements[kind].append(stat)
                    print(json.dumps({"module": source.stem, "variant": kind, "pair": iteration, **stat}), flush=True)

            adopted = all(
                c["wall_seconds"] < o["wall_seconds"]
                for o, c in zip(measurements["original"], measurements["candidate"], strict=True)
            )
            source.write_bytes(candidate if adopted else original)
            if adopted:
                selected.append(source)
                folder = temp / source.stem / "candidate" / "2"
                for artifact in folder.glob(source.with_suffix(".olean").name + "*"):
                    shutil.copyfile(artifact, LIB / source.parent / artifact.name)
            print(json.dumps({"module": source.stem, "adopted": adopted, **measurements}), flush=True)

    patch = subprocess.check_output(["git", "diff", "--binary", "--", *map(str, selected)]) if selected else b""
    output.write_bytes(patch)
    print(json.dumps({"selected_modules": [path.stem for path in selected]}), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--patch", type=Path, required=True)
    args = parser.parse_args()
    compare(args.patch)


if __name__ == "__main__":
    main()
