#!/usr/bin/env bash
# Compile the three concrete constructions into a fresh temporary directory.
# Run through the pinned project: lake env bash ./check.sh
set -euo pipefail
SOURCE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
BUILD="$(mktemp -d)"
trap 'rm -rf -- "$BUILD"' EXIT
export LEAN_PATH="$BUILD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for f in \
  SpectralH92Arithmetic SpectralH92Bridge SpectralH92Tag SpectralH92Families SpectralH92Transport \
  SpectralH92Gram SpectralH92Witness SpectralH92Pad SpectralH92Concrete SpectralH92Final3 \
  SpectralH92Real SpectralH92Prime SpectralH89Tag SpectralH89Arithmetic SpectralH89Balance \
  SpectralH89TagStars SpectralH89Families SpectralH89Gram SpectralH89Harmonic SpectralH89Final \
  Signed21Defs Signed21Arithmetic Signed21Orbit Signed21Counting Signed21Faces \
  Signed21Gram Signed21Geometry Signed21Eigen Signed21Hoffman Signed21Final; do
  printf 'Compiling %s\n' "$f"
  lean -s 65536 --root="$SOURCE" -o "$BUILD/$f.olean" "$SOURCE/$f.lean"
done
