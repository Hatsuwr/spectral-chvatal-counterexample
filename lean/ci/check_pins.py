"""Verify the lockfile, and optionally checked-out dependency revisions."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--checkouts", action="store_true")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
pins = json.loads((root / "dependency-pins.json").read_text())
manifest = json.loads((root / "lake-manifest.json").read_text())
assert (root / "lean-toolchain").read_text().strip() == pins["lean"]["toolchain"]
assert {p["name"]: p["rev"] for p in manifest["packages"]} == pins["packages"]
assert '"' + pins["mathlib"]["commit"] + '"' in (root / "lakefile.lean").read_text()
upstream = json.loads((root / "upstream-mathlib-manifest.json").read_text())
assert {p["name"]: p["rev"] for p in upstream["packages"]} == {
    name: rev for name, rev in pins["packages"].items() if name != "mathlib"
}
for line in (root / "SHA256SUMS").read_text().splitlines():
    digest, filename = line.split(maxsplit=1)
    filename = filename.lstrip("*")
    assert hashlib.sha256((root / filename).read_bytes()).hexdigest() == digest, filename
if args.checkouts:
    for package in manifest["packages"]:
        checkout = root / manifest["packagesDir"] / package["name"]
        actual = subprocess.check_output(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
        ).strip()
        assert actual == package["rev"], (package["name"], actual, package["rev"])
print("Verified source hashes and dependency pins" + (" including checkouts" if args.checkouts else ""))
