# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Hatsuwr and contributors
"""Replay the two independent implementations and cross-check their exact outputs."""
from fractions import Fraction
from math import comb
from pathlib import Path
import hashlib
import json
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run normal Python: assertions are part of the exact verification.")

ROOT = Path(__file__).resolve().parent
for line in (ROOT / "SHA256SUMS").read_text().splitlines():
    expected, name = line.split("  ", 1)
    actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit("Package checksum mismatch: " + name)
print("PASS: package integrity manifest")

LOGS = ROOT / "logs"
LOGS.mkdir(exist_ok=True)
programs = [
    ("primary", "primary/verify_offset_completion.py"),
    ("independent", "independent/verify.py"),
]
executions = []
for label, relative in programs:
    completed = subprocess.run(
        [sys.executable, str(ROOT / relative)], cwd=ROOT,
        text=True, capture_output=True, check=False,
    )
    output = completed.stdout
    if completed.stderr:
        output += "\nSTDERR:\n" + completed.stderr
    (LOGS / (label + ".log")).write_text(output)
    executions.append({"program": relative, "exit_code": completed.returncode})
    if completed.returncode:
        print(output)
        raise SystemExit("FAILED: " + relative)
    print("PASS: " + relative)

primary = json.loads((ROOT / "primary/exact_constants.json").read_text())
independent = json.loads((ROOT / "independent/exact_results.json").read_text())
matches = [
    ("seed_tag_faces", "tag_faces"), ("seed_face_count", "face_count"),
    ("seed_largest_star", "largest_star"), ("seed_score", "score"),
    ("seed_gap", "gap"), ("seed_gap_lower", "gap_floor"),
    ("certificate_rank", "certificate_rank"), ("offset", "offset"),
    ("new_ground_bound", "ground_bound"), ("maximum_face_bound", "maximum_face_bound"),
    ("asymptotic_skeleton_density", "beta"),
    ("active_beta_critical", "active_critical_density"),
    ("active_limiting_margin_at_beta_328_over_803", "active_limit_gap"),
]
for left, right in matches:
    assert primary[left] == independent[right], (left, right)
assert Fraction(primary["offset_bound"]) / primary["seed_gap_lower"] == Fraction(independent["power_ratio"])
assert independent["entry_cases"] == 364
assert independent["base_faces"] == 8030
assert independent["strict_integer_margin"] > 0

# Exact finite comparisons used in Part III; the general bound is a written proof.
half_margin = 41 * 8030 * independent["A"] - 100 * independent["J"]
assert half_margin > 0
u7 = Fraction(comb(14, 7), 4**7)
u10 = Fraction(comb(20, 10), 4**10)
assert u7 == Fraction(429, 2048) < Fraction(9, 41)
assert u10 == Fraction(46189, 262144) < Fraction(9, 50)

summary = {
    "status": "PASS",
    "arithmetic_implementations": 2,
    "executions": executions,
    "cross_checked_fields": [left for left, _ in matches],
    "offset_power_ratio_agreement": True,
    "base_faces": independent["base_faces"],
    "gram_entry_cases": independent["entry_cases"],
    "score_gap_floor": independent["gap_floor"],
    "certificate_rank": independent["certificate_rank"],
    "half_bound_integer_margin": half_margin,
    "half_cutoff_even_comparison": str(u7) + " < 9/41",
    "half_cutoff_odd_comparison": str(u10) + " < 9/50",
    "written_scope": "Uniform completion, exact ranks, near-half density, the universal half-size bound, and passive-route limits are written proofs, not extrapolations from finite tests.",
    "new_lean_statement": False,
}
(LOGS / "run_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print("PASS: exact agreement between the two independent replays")
print("PASS: explicit half-bound integer and rational comparisons")
print("PASS: all packaged arithmetic checks")
