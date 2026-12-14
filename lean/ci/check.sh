#!/usr/bin/env bash
# CI/local entry point. Requires elan (lean/lake), git, Python 3 and Bash.
set -euo pipefail
PROJECT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$PROJECT_DIR"

python3 ci/check_pins.py
mkdir -p build-logs
LEAN_VERSION="$(lake env lean --version)"
case "$LEAN_VERSION" in
  *"version 4.19.0"*"6caaee842e94"*) ;;
  *) printf '%s\n' "Unexpected Lean toolchain: $LEAN_VERSION" >&2; exit 1 ;;
esac
printf '%s\n' "$LEAN_VERSION" | tee build-logs/toolchain.txt

# The checked-in manifest pins every dependency; deliberately do not run
# `lake update`, which would replace this reproducibility lockfile.
# Set SPECTRALH92_SKIP_CACHE=1 only when the pinned dependency build artifacts
# are already available on the runner.
if [[ "${SPECTRALH92_SKIP_CACHE:-0}" != 1 ]]; then
  lake exe cache get 2>&1 | tee build-logs/cache.txt
fi
python3 ci/check_pins.py --checkouts

# The combined checker compiles all 30 modules
# into a fresh temporary directory and prints all four final axiom audits.
lake env bash ./check.sh 2>&1 | tee build-logs/kernel-check.txt
python3 ci/check_pins.py --checkouts
python3 - <<'PY'
from pathlib import Path
log = Path("build-logs/kernel-check.txt").read_text()
for theorem in (
    "SpectralH92.spectral_chvatal_prime_counterexample_92_real",
    "SpectralH89.spectral_chvatal_prime_counterexample_89_real",
    "Signed21.spectral_chvatal_counterexample_21_real",
    "Signed21.weighted_hoffman_gap_21",
):
    expected = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in log:
        raise SystemExit(f"Expected axiom audit missing for {theorem}; inspect kernel-check.txt")
print("All four entry theorems compiled with the expected standard axioms")
PY
