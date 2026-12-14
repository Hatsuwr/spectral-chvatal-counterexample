import Signed21Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
A rational weighted Gram certificate from a single common handle.
The semidefinite condition is proved against arbitrary real test vectors.
There is no sign condition on products between intersecting faces.
-/

open scoped BigOperators Matrix

namespace Signed21

variable {F C : Type} [Fintype F] [Fintype C]

private theorem sumGram {R : Type} [CommSemiring R] (w : C → R) (x : F → C → R) :
    (∑ i, ∑ j, ∑ c, w c * (x i c * x j c)) =
      ∑ c, w c * ((∑ i, x i c) * (∑ i, x i c)) := by
  calc
    _ = ∑ i, ∑ c, ∑ j, w c * (x i c * x j c) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]

private theorem gramPSD (w : C → ℚ) (x : F → C → ℚ) (s : ℚ)
    (hw : ∀ c, 0 < w c) (hs : 0 < s) :
    (Matrix.map (fun i j => dot w (x i) (x j) / s : Matrix F F ℚ)
      (fun a => (a : ℝ))).PosSemidef := by
  constructor
  · ext i j
    have h (c : C) : x j c * x i c = x i c * x j c := mul_comm _ _
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, dot, h]
  · intro z
    let y (i : F) (c : C) : ℝ := z i * (x i c : ℝ)
    let u (c : C) : ℝ := ((w c / s : ℚ) : ℝ)
    have hu (c : C) : 0 ≤ u c := by
      unfold u
      exact_mod_cast (div_nonneg (hw c).le hs.le)
    refine le_trans (b := ∑ c, u c * ((∑ i, y i c) * (∑ i, y i c))) ?_ ?_
    · exact Finset.sum_nonneg (fun c _ => mul_nonneg (hu c) (mul_self_nonneg _))
    · apply le_of_eq
      rw [← sumGram u y]
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, star_trivial, dot, u, y,
        Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro c _
      ring

private theorem completeSquare (w h a : C → ℚ) (t : ℚ) (hw : ∀ c, 0 < w c) :
    t * dot w a h + t * (dot w a h - t * dot w h h) ≤ dot w a a := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  apply sub_nonneg.mp
  refine le_trans (mul_nonneg (hw c).le (sq_nonneg (a c - t * h c))) (le_of_eq ?_)
  ring

/-- Completing the weighted square of the row sum minus t times the handle
converts the strict projection bound to a strict Gram objective bound. -/
private theorem gramScore (w h : C → ℚ) (x : F → C → ℚ) (t : ℚ)
    (ht : 0 < t) (hw : ∀ c, 0 < w c)
    (hx : ∀ i, dot w (x i) (x i) = dot w (x i) h)
    (hs : t * dot w h h < ∑ i, dot w (x i) (x i)) :
    t * (∑ i, dot w (x i) (x i)) < ∑ i, ∑ j, dot w (x i) (x j) := by
  let a (c : C) := ∑ i, x i c
  have cross : (∑ i, dot w (x i) (x i)) = ∑ c, w c * (a c * h c) := by
    simp_rw [hx]
    unfold dot
    rw [Finset.sum_comm]
    simp only [a, Finset.sum_mul, Finset.mul_sum]
  calc
    _ < t * (∑ i, dot w (x i) (x i)) +
        t * ((∑ i, dot w (x i) (x i)) - t * dot w h h) :=
      lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hs))
    _ ≤ _ := by
      rw [cross]
      unfold dot
      rw [sumGram w x]
      exact completeSquare w h a t hw

/-- The rational matrix is indexed by the actual finite set of rows.
Only the positivity assertion needs scalar extension to the reals. -/
theorem certificate (w h : C → ℚ) (x : F → C → ℚ) (D : F → F → Prop) (t : ℚ)
    (ht : 0 < t) (hw : ∀ c, 0 < w c) (hh : 0 < dot w h h)
    (hx : ∀ i, dot w (x i) (x i) = dot w (x i) h)
    (hd : ∀ i j, D i j → dot w (x i) (x j) = 0)
    (hs : t * dot w h h < ∑ i, dot w (x i) (x i)) :
    ∃ M : Matrix F F ℚ, (M.map (fun a => (a : ℝ))).PosSemidef ∧
      (∑ i, M i i) = 1 ∧ (∀ i j, D i j → M i j = 0) ∧ t < ∑ i, ∑ j, M i j := by
  let s := ∑ i, dot w (x i) (x i)
  have hpos : 0 < s := lt_trans (mul_pos ht hh) hs
  refine ⟨fun i j => dot w (x i) (x j) / s, gramPSD w x s hw hpos, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hpos.ne'
  · intro i j hij
    change dot w (x i) (x j) / s = 0
    rw [hd i j hij, zero_div]
  · simp only [← Finset.sum_div]
    exact (lt_div_iff₀ hpos).mpr (gramScore w h x t ht hw hx hs)

/-- Interpret all entries of the rational certificate in the reals. -/
def realMatrix (M : Matrix F F ℚ) : Matrix F F ℝ := M.map (fun a => (a : ℝ))

theorem certificate_real (w h : C → ℚ) (x : F → C → ℚ) (D : F → F → Prop) (t : ℚ)
    (ht : 0 < t) (hw : ∀ c, 0 < w c) (hh : 0 < dot w h h)
    (hx : ∀ i, dot w (x i) (x i) = dot w (x i) h)
    (hd : ∀ i j, D i j → dot w (x i) (x j) = 0)
    (hs : t * dot w h h < ∑ i, dot w (x i) (x i)) :
    ∃ M : Matrix F F ℚ, (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, D i j → realMatrix M i j = 0) ∧
      (t : ℝ) < ∑ i, ∑ j, realMatrix M i j := by
  obtain ⟨M, hpsd, htr, hz, hobj⟩ := certificate w h x D t ht hw hh hx hd hs
  refine ⟨M, hpsd, ?_, ?_, ?_⟩
  · simp only [realMatrix, Matrix.map_apply, ← Rat.cast_sum, htr, Rat.cast_one]
  · intro i j hdis
    simp only [realMatrix, Matrix.map_apply, hz i j hdis, Rat.cast_zero]
  · simp only [realMatrix, Matrix.map_apply, ← Rat.cast_sum]
    exact_mod_cast hobj

end Signed21
