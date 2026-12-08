import SpectralH92Gram

namespace SpectralH92
open scoped BigOperators Matrix
open Finset

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]

def incidence (e : U ↪ V) : Matrix U V ℚ :=
  fun i j => if e i = j then 1 else 0

def padded (e : U ↪ V) (M : Matrix U U ℚ) : Matrix V V ℚ :=
  (incidence e)ᴴ * M * incidence e

theorem padded_psd (e : U ↪ V) {M : Matrix U U ℚ} (hM : M.PosSemidef) :
    (padded e M).PosSemidef := by
  exact hM.conjTranspose_mul_mul_same (incidence e)

theorem padded_range (e : U ↪ V) (M : Matrix U U ℚ) (i j : U) :
    padded e M (e i) (e j) = M i j := by
  classical
  simp [padded, incidence, Matrix.mul_apply, e.injective.eq_iff, ite_mul, mul_ite]

theorem padded_left_zero (e : U ↪ V) (M : Matrix U U ℚ) (i j : V)
    (hi : i ∉ Set.range e) : padded e M i j = 0 := by
  classical
  have h (a : U) : e a ≠ i := fun q => hi ⟨a,q⟩
  simp [padded, incidence, Matrix.mul_apply, h]

theorem padded_right_zero (e : U ↪ V) (M : Matrix U U ℚ) (i j : V)
    (hj : j ∉ Set.range e) : padded e M i j = 0 := by
  classical
  have h (a : U) : e a ≠ j := fun q => hj ⟨a,q⟩
  simp [padded, incidence, Matrix.mul_apply, h]

theorem sum_embed_of_zero (e : U ↪ V) (f : V → ℚ)
    (hf : ∀ j, j ∉ Set.range e → f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc
    ∑ j, f j = ∑ j ∈ (Finset.univ : Finset U).map e, f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hf j
      simpa [Set.mem_range] using hj
    _ = _ := Finset.sum_map _ _ _

theorem padded_trace (e : U ↪ V) (M : Matrix U U ℚ) :
    ∑ j, padded e M j j = ∑ i, M i i := by
  rw [sum_embed_of_zero e _ (fun j hj => padded_left_zero e M j j hj)]
  simp [padded_range]

theorem padded_score (e : U ↪ V) (M : Matrix U U ℚ) :
    (∑ j, ∑ k, padded e M j k) = ∑ i, ∑ l, M i l := by
  have h (j : V) :
      (∑ k, padded e M j k) = ∑ l, padded e M j (e l) :=
    sum_embed_of_zero e _ (fun k hk => padded_right_zero e M j k hk)
  simp_rw [h]
  rw [sum_embed_of_zero e _ (fun j hj => by simp [padded_left_zero e M _ _ hj])]
  simp [padded_range]

theorem padded_edge_zero (e : U ↪ V) (M : Matrix U U ℚ)
    (D : V → V → Prop) (h : ∀ i j, D (e i) (e j) → M i j = 0)
    (a b : V) (hab : D a b) : padded e M a b = 0 := by
  classical
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ha
    by_cases hb : b ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hb
      rw [padded_range]
      exact h i j hab
    · exact padded_right_zero e M _ _ hb
  · exact padded_left_zero e M _ _ ha

end SpectralH92
