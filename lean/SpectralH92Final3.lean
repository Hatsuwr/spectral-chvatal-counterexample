import SpectralH92Concrete
import SpectralH92Pad
import SpectralH92Transport

namespace SpectralH92
open scoped BigOperators Matrix
open Finset SpectralH92Families
set_option maxHeartbeats 200000
set_option maxRecDepth 3000

theorem spectral92_certificate_actual :
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      M.PosSemidef ∧ (∑ i, M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → M i j = 0) ∧
      (largestProductStar : ℚ) < ∑ i, ∑ j, M i j := by
  obtain ⟨M,hP,hT,hD,hS⟩ := spectral92_split_certificate
  refine ⟨padded activeToGround M, padded_psd activeToGround hP, ?_, ?_, ?_⟩
  · rw [padded_trace]
    exact hT
  · intro i j hij
    apply padded_edge_zero activeToGround M (fun a b : GroundIndex => Disjoint a.1 b.1) _ i j hij
    intro a b h
    exact hD a b (active_disjoint_old a b h) (active_disjoint_projections a b h).2
  · rw [padded_score]
    exact hS

/-- The 92-point hereditary family has a rational feasible theta matrix on
its nonempty vertices, whose value is strictly above its maximum star. -/
theorem spectral_chvatal_counterexample_92 :
    Fintype.card Ground = 92 ∧ downClosed family ∧
    ∅ ∉ nonemptyRows ∧
    (∀ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) ≤ largestProductStar) ∧
    (∃ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) = largestProductStar) ∧
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      M.PosSemidef ∧ (∑ i, M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → M i j = 0) ∧
      (largestProductStar : ℚ) < ∑ i, ∑ j, M i j := by
  have hk := stated_example_counts.2.2.2.2
  refine ⟨ground_size, family_down, empty_not_a_row, ?_, ?_, spectral92_certificate_actual⟩
  · intro i
    rw [stars_unchanged, hk]
    exact_mod_cast largest_star.1 i
  · obtain ⟨i,hi⟩ := largest_star.2
    refine ⟨i, ?_⟩
    rw [stars_unchanged, hk]
    exact_mod_cast hi

#print axioms SpectralH92.spectral_chvatal_counterexample_92
end SpectralH92
