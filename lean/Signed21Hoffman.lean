import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! The weighted Hoffman obstruction, with the empty-vertex convention.
The witness can live on any subset F of the vertices G of the Hoffman
matrix. The hypothesis H + s I ⪰ 0 says that −s is a lower spectral
bound. The argument applies to every such shift and uses no duality. -/

namespace Signed21
open Finset
open scoped Matrix

variable {F G : Type} [Fintype F] [Fintype G]

/-- Two real positive semidefinite matrices have nonnegative pairing. -/
private theorem pairing (W A : Matrix F F ℝ) (hw : W.PosSemidef) (ha : A.PosSemidef) :
    0 ≤ ∑ i, ∑ j, W i j * A i j := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hw
  calc
    0 ≤ ∑ k, dotProduct (star (B k)) (A *ᵥ (B k)) := sum_nonneg fun k _ => ha.2 _
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, star_trivial, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring

variable [Nonempty G] [DecidableEq G]

/-- Project away the constant vector by congruence with I − J/n. -/
private theorem remove_constant (A : Matrix G G ℝ) (r : ℝ)
    (ha : A.PosSemidef) (hr : ∀ i, ∑ j, A i j = r) :
    Matrix.PosSemidef (fun i j => A i j - r / (Fintype.card G : ℝ)) := by
  let n : ℝ := Fintype.card G
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let C : Matrix G G ℝ := fun _ _ => 1 / n
  let B : Matrix G G ℝ := fun i j => A i j - r / n
  have hAB : A * (1 - C) = B := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, C, B, ← sum_mul, hr]
    ring
  have hcols (j : G) : ∑ i, B i j = 0 := by
    have hcol : (∑ i, A i j) = r := by
      rw [← hr j]
      exact sum_congr rfl fun i _ => by simpa using ha.1.apply j i
    simp only [B, sum_sub_distrib, hcol, sum_const, card_univ, nsmul_eq_mul]
    change r - n * (r / n) = 0
    rw [mul_div_cancel₀ _ hn.ne', sub_self]
  have hB : (1 - C)ᴴ * B = B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, C,
      star_trivial, ← mul_sum, hcols, mul_zero, sub_zero]
  have hp := ha.conjTranspose_mul_mul_same (1 - C)
  rw [Matrix.mul_assoc, hAB, hB] at hp
  exact hp

/-- The objective of a normalized witness lower-bounds every admissible
weighted Hoffman bound on the ambient vertex set, including its looped
empty face. Support is only needed on pairs in the image of e. -/
theorem hoffman (e : F ↪ G) (D : F → F → Prop) (W : Matrix F F ℝ) (t : ℝ)
    (hw : W.PosSemidef) (htr : (∑ i, W i i) = 1) (hd : ∀ i j, D i j → W i j = 0)
    (ht : t < ∑ i, ∑ j, W i j) (H : Matrix G G ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hD : ∀ i j, ¬ D i j → H (e i) (e j) = 0) (h1 : ∀ i, ∑ j, H i j = 1)
    (hPSD : (H + s • (1 : Matrix G G ℝ)).PosSemidef) :
    t < (Fintype.card G : ℝ) * s / (1 + s) := by
  classical
  let n : ℝ := Fintype.card G
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let A := H + s • (1 : Matrix G G ℝ)
  have hrow (i : G) : ∑ j, A i j = 1 + s := by
    simp [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sum_add_distrib, h1]
  let B : Matrix G G ℝ := fun i j => A i j - (1+s)/n
  have hp : B.PosSemidef := remove_constant A (1+s) hPSD hrow
  have hz := pairing W (B.submatrix e e) hw (hp.submatrix e)
  have entry (i j : F) :
      W i j * (B.submatrix e e) i j = (if i = j then W i j * s else 0) -
        W i j * ((1+s)/n) := by
    have hzero : W i j * H (e i) (e j) = 0 := by
      by_cases d : D i j
      · rw [hd i j d, zero_mul]
      · rw [hD i j d, mul_zero]
    simp only [Matrix.submatrix_apply, B, A, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, e.injective.eq_iff, mul_sub, mul_add, hzero, zero_add]
    by_cases hi : i = j <;> simp [hi]
  simp only [entry, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← sum_mul, htr, one_mul] at hz
  apply lt_of_lt_of_le ht
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos hs)).2
  rw [mul_comm n s]
  apply (div_le_iff₀ hn).mp
  rw [mul_div_assoc]
  exact sub_nonneg.mp hz

/-- Specialization for certificates with rational entries and real PSD. -/
theorem hoffman_rat (e : F ↪ G) (D : F → F → Prop) (W : Matrix F F ℚ) (t : ℚ)
    (hw : (W.map (fun a => (a : ℝ))).PosSemidef) (htr : (∑ i, W i i) = 1)
    (hd : ∀ i j, D i j → W i j = 0) (ht : t < ∑ i, ∑ j, W i j)
    (H : Matrix G G ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hD : ∀ i j, ¬ D i j → H (e i) (e j) = 0) (h1 : ∀ i, ∑ j, H i j = 1)
    (hPSD : (H + s • (1 : Matrix G G ℝ)).PosSemidef) :
    (t : ℝ) < (Fintype.card G : ℝ) * s / (1 + s) := by
  apply hoffman e D _ _ hw _ _ _ H s hs hD h1 hPSD
  · simp only [Matrix.map_apply, ← Rat.cast_sum, htr, Rat.cast_one]
  · intro i j hij
    simp only [Matrix.map_apply, hd i j hij, Rat.cast_zero]
  · simpa only [Matrix.map_apply, ← Rat.cast_sum, Rat.cast_lt] using ht

end Signed21
