import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The shift used in the Hoffman bound is minus the least of the
real eigenvalues in Mathlib's spectral theorem for Hermitian matrices. -/

open scoped Matrix ComplexOrder

namespace Signed21

variable {V : Type} [Fintype V] [DecidableEq V] {H : Matrix V V ℝ}

/-- Shifting by a lower spectral bound produces a positive semidefinite matrix. -/
theorem shifted_psd (hH : H.IsHermitian) (s : ℝ) (hl : ∀ i, -s ≤ hH.eigenvalues i) :
    (H + s • (1 : Matrix V V ℝ)).PosSemidef := by
  let U : Matrix V V ℝ := hH.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have he : H = U * Matrix.diagonal hH.eigenvalues * Uᴴ := hH.spectral_theorem
  have hd : Matrix.diagonal (fun i => hH.eigenvalues i + s) =
      Matrix.diagonal hH.eigenvalues + s • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hp : (Matrix.diagonal (fun i => hH.eigenvalues i + s)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => neg_le_iff_add_nonneg.mp (hl i))
  have h := hp.mul_mul_conjTranspose_same U
  rw [hd, mul_add, add_mul, ← he, mul_smul_comm, mul_one, smul_mul_assoc, hu] at h
  exact h

/-- The minimum over the full list of eigenvalues, with multiplicity. -/
noncomputable def leastEigenvalue (hH : H.IsHermitian) [Nonempty V] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- For any real symmetric matrix with at least one zero diagonal entry,
the Hoffman shift is nonnegative and gives the required PSD constraint. -/
theorem hoffman_shift (hH : H.IsHermitian) [Nonempty V] (hd : ∃ i, H i i = 0) :
    0 ≤ -leastEigenvalue hH ∧
      (H + (-leastEigenvalue hH) • (1 : Matrix V V ℝ)).PosSemidef := by
  have hs := shifted_psd hH (-leastEigenvalue hH) (by
    intro i
    rw [neg_neg]
    exact Finset.inf'_le _ (Finset.mem_univ i))
  refine ⟨?_, hs⟩
  obtain ⟨i, hi⟩ := hd
  have h := hs.2 (Pi.single i 1)
  simpa only [star_trivial, single_dotProduct, one_mul, Matrix.mulVec_single_one,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    hi, zero_add, smul_eq_mul, mul_one] using h

end Signed21
