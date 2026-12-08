import SpectralH92Final3
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.ContinuousOn

namespace SpectralH92
open scoped BigOperators Matrix
open Finset SpectralH92Families

variable {U : Type*} [Fintype U]

def realMatrix (M : Matrix U U ℚ) : Matrix U U ℝ := fun i j => (M i j : ℝ)

theorem real_psd_of_rat_psd (M : Matrix U U ℚ) (hM : M.PosSemidef) :
    (realMatrix M).PosSemidef := by
  constructor
  · change (realMatrix M)ᴴ = realMatrix M
    ext i j
    have h := congrFun (congrFun hM.1 i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h ⊢
    exact congrArg (fun v : ℚ => (v : ℝ)) h
  · intro x
    let q : (U → ℝ) → ℝ := fun v => ∑ i, ∑ j, v i * ((M i j : ℝ) * v j)
    have hq : Continuous q := by
      unfold q
      apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact (continuous_apply i).mul (continuous_const.mul (continuous_apply j))
    have hclosed : IsClosed {v : U → ℝ | 0 ≤ q v} := isClosed_le continuous_const hq
    have hd : DenseRange (fun z : U → ℚ => fun i => (z i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.isDenseEmbedding_coe_real.dense)
    have hrat (z : U → ℚ) : 0 ≤ q (fun i => (z i : ℝ)) := by
      have hz := hM.2 z
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at hz
      have hz' : (0 : ℝ) ≤ ((∑ i : U, (∑ j : U, (z i * (M i j * z j)))) : ℚ) := by
        exact_mod_cast hz
      unfold q
      simpa only [Rat.cast_sum, Rat.cast_mul] using hz' 
    have hx : 0 ≤ q x := hd.induction_on x hclosed hrat
    simpa only [q, realMatrix, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] using hx

theorem spectral_chvatal_counterexample_92_real :
    Fintype.card Ground = 92 ∧ downClosed family ∧
    ∅ ∉ nonemptyRows ∧
    (∀ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) ≤ largestProductStar) ∧
    (∃ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) = largestProductStar) ∧
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → realMatrix M i j = 0) ∧
      (largestProductStar : ℝ) < ∑ i, ∑ j, realMatrix M i j := by
  obtain ⟨hg,hf,he,hs,heq,M,hpsd,htr,hdis,hgap⟩ := spectral_chvatal_counterexample_92
  refine ⟨hg,hf,he,hs,heq,M,real_psd_of_rat_psd M hpsd,?_ ,?_,?_⟩
  · unfold realMatrix
    exact_mod_cast htr
  · intro i j hij
    unfold realMatrix
    exact_mod_cast hdis i j hij
  · unfold realMatrix
    exact_mod_cast hgap

#print axioms SpectralH92.spectral_chvatal_counterexample_92_real
end SpectralH92
