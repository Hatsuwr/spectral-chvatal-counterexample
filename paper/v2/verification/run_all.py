"""Run all exact checks for this revision with Python 3.10 or later."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", default=1, type=int,
                        help="number of processes in the seven-point search")
    args = parser.parse_args()
    if args.workers < 1 or sys.version_info < (3, 10):
        parser.error("Use Python 3.10 or later and a positive worker count.")
    for name in ["check_projections.py", "check_full_cube.py", "check_21.py", "check_products.py",
                 "three/three_check.py", "eight/verify3.py", "seven/verify.py"]:
        src = ROOT/name
        print("\nChecking", name, flush=True)
        extra = ["--workers", str(args.workers)] if name.startswith("seven/") else []
        subprocess.run([sys.executable, "-I", "-B", src.name, *extra],
                       cwd=src.parent, check=True)
    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
