import Lake
open Lake DSL

package spectralH92

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib SpectralH92 where
  roots := #[
    `SpectralH92Arithmetic,
    `SpectralH92Bridge,
    `SpectralH92Tag,
    `SpectralH92Families,
    `SpectralH92Transport,
    `SpectralH92Gram,
    `SpectralH92Witness,
    `SpectralH92Pad,
    `SpectralH92Concrete,
    `SpectralH92Final3,
    `SpectralH92Real,
    `SpectralH92Prime,
    `SpectralH89Tag,
    `SpectralH89Arithmetic,
    `SpectralH89Balance,
    `SpectralH89TagStars,
    `SpectralH89Families,
    `SpectralH89Gram,
    `SpectralH89Harmonic,
    `SpectralH89Final,
    `Signed21Defs,
    `Signed21Arithmetic,
    `Signed21Orbit,
    `Signed21Counting,
    `Signed21Faces,
    `Signed21Gram,
    `Signed21Geometry,
    `Signed21Eigen,
    `Signed21Hoffman,
    `Signed21Final
  ]
