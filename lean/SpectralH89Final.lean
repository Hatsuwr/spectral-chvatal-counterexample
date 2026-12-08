import SpectralH89Families
import SpectralH89Harmonic
import SpectralH89Gram

open scoped BigOperators Matrix
open Finset SpectralH92
namespace SpectralH89
set_option maxRecDepth 3600
set_option maxHeartbeats 1400000
attribute [local irreducible] tags base

abbrev BaseIndex := ↥base
abbrev TagIndex := ↥tagRows
abbrev Active := BaseIndex × TagIndex
abbrev Actual := ↥rows

def xBase (s : BaseIndex) := x89 s.1.toLeft
def yBase (s : BaseIndex) := y89 s.1.toLeft
def qTag (s : TagIndex) := tagVec s.1

theorem sum_base_rank (f : ℕ → ℤ) :
    (∑ s : BaseIndex, f s.1.toLeft.card) = total f := by
  change (∑ s ∈ base.attach, f s.1.toLeft.card) = _
  rw [Finset.sum_attach base (fun s => f s.toLeft.card)]
  have hr : ∀ s ∈ base, s.toLeft.card < 14 := by
    intro s _
    exact Nat.lt_succ_of_le (by simpa using s.toLeft.card_le_univ)
  rw [sum_by_rank base (fun s => s.toLeft.card) 14 f hr]
  unfold total
  apply Finset.sum_congr rfl
  intro j _
  rw [base_rank_exact]

theorem xTrace : baseTrace xBase = 2*(A:ℚ) := by
  unfold baseTrace xBase
  simp_rw [x89_norm, ← Finset.mul_sum, ← Int.cast_sum, sum_base_rank, A]

theorem yTrace : baseTrace yBase = (B:ℚ) := by
  unfold baseTrace yBase
  simp_rw [y89_norm, ← Int.cast_sum, sum_base_rank, B]

theorem balanced_base (i j : Old) :
    (∑ s : BaseIndex, ind s.1.toLeft i) = ∑ s : BaseIndex, ind s.1.toLeft j := by
  change (∑ s ∈ base.attach, ind s.1.toLeft i) = ∑ s ∈ base.attach, ind s.1.toLeft j
  rw [Finset.sum_attach base (fun s => ind s.toLeft i),
      Finset.sum_attach base (fun s => ind s.toLeft j)]
  have h (x : Old) : (∑ s ∈ base, ind s.toLeft x) = 20228 := by
    simp only [ind, mem_toLeft, Finset.sum_boole]
    change ((SpectralH92Families.star base (Sum.inl x)).card : ℚ) = 20228
    rw [base_star_old]
    norm_num
  rw [h i,h j]

theorem xScore : baseScore xBase = 2*(J:ℚ) := by
  rw [baseScore_eq_sum_sq,Fintype.sum_sum_type]
  have hz (i j : Old) :
      (∑ s : BaseIndex, (K:ℚ)*(ind s.1.toLeft i-ind s.1.toLeft j)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, balanced_base i j, sub_self, mul_zero]
  have hx (b : Bool) : (∑ s : BaseIndex, xBase s (Sum.inr b)) = (total xLast : ℚ) := by
    rw [← sum_base_rank xLast, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp [xBase,x89,oldX,xLast]
  have hl (ij : Old × Old) : (∑ s : BaseIndex, xBase s (Sum.inl ij)) = 0 := hz _ _
  simp only [hl, hx, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero,
    zero_add, Fintype.sum_bool,J, Int.cast_pow]
  ring

theorem numeric_pair :
    0 < (A:ℚ)*(P:ℚ)+(B:ℚ)*harmonic ∧
    (largest:ℚ)*((A:ℚ)*(P:ℚ)+(B:ℚ)*harmonic) < (J:ℚ)*(P:ℚ)^2 := by
  have hH : (0:ℚ) < (H:ℚ) := by exact_mod_cast Hpos
  have h1 : 0 < (traceNum:ℚ) := by exact_mod_cast integer_certificate.1
  have h2 : (largest:ℚ)*(traceNum:ℚ) < (scoreNum:ℚ) := by exact_mod_cast integer_certificate.2
  have ht : (traceNum:ℚ) = ((A:ℚ)*(P:ℚ)+(B:ℚ)*harmonic)*(H:ℚ) := by
    simp only [traceNum, Int.cast_add, Int.cast_mul, Int.cast_natCast, Hnum_cast]
    ring
  have hs : (scoreNum:ℚ) = (J:ℚ)*(P:ℚ)^2*(H:ℚ) := by
    simp only [scoreNum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [ht] at h1 h2
  rw [hs, ← mul_assoc] at h2
  exact ⟨pos_of_mul_pos_left h1 hH.le, (mul_lt_mul_right hH).mp h2⟩

def excludes (a b : Active) : Prop :=
  Disjoint a.1.1.toLeft b.1.1.toLeft ∧ Disjoint a.2.1 b.2.1

theorem certificate_split :
    ∃ M : Matrix Active Active ℚ,
      M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ a b, excludes a b → M a b = 0) ∧
      (∀ a b, 0 ≤ M a b) ∧ (largest:ℚ) < scoreQ M := by
  apply normalized_certificate_prime xBase yBase qTag excludes
  · exact tagVec_center_of_balanced (fun s : TagIndex => s.1) tagRows_balanced
  · intro a b h
    change dot (x89 _) (x89 _) + dot (y89 _) (y89 _) * dot (tagVec _) (tagVec _) = 0
    rw [old_match89 _ _ h.1, tagVec_disjoint _ _ (tagRows_card_pos _) (tagRows_card_pos _) h.2]
    ring
  · intro a b
    exact witness_nonnegative _ _ _ _ (tagRows_card_pos _) (tagRows_card_pos _)
  · have hq : tagTrace qTag = 2*harmonic := tag_trace
    rw [xTrace,yTrace,tagRows_count,hq]
    linarith only [numeric_pair.1]
  · have hq : tagTrace qTag = 2*harmonic := tag_trace
    rw [xTrace,yTrace,tagRows_count,hq,xScore]
    nlinarith only [numeric_pair.2]

def emb : Active ↪ Actual := by
  unfold Actual rows family
  exact joinNonemptyEmbedding base tags

theorem emb_val (a : Active) : (emb a).val = a.1.val.disjSum a.2.val := rfl

theorem disjoint_excludes (a b : Active) (h : Disjoint (emb a).val (emb b).val) :
    excludes a b := by
  rw [emb_val, emb_val] at h
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp h)
      (Finset.inl_mem_disjSum.mpr (Finset.mem_toLeft.mp hx))
      (Finset.inl_mem_disjSum.mpr (Finset.mem_toLeft.mp hy))
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.disjoint_left.mp h)
      (Finset.inr_mem_disjSum.mpr hx) (Finset.inr_mem_disjSum.mpr hy)

private theorem padded_nonnegative89 (M : Matrix Active Active ℚ)
    (hM : ∀ a b, 0 ≤ M a b) (a b : Actual) : 0 ≤ padded emb M a b := by
  classical
  by_cases ha : a ∈ Set.range emb
  · obtain ⟨i,rfl⟩ := ha
    by_cases hb : b ∈ Set.range emb
    · obtain ⟨j,rfl⟩ := hb
      rw [padded_range]
      exact hM i j
    · rw [padded_right_zero emb M _ _ hb]
  · rw [padded_left_zero emb M _ _ ha]

theorem certificate_actual :
    ∃ M : Matrix Actual Actual ℚ, M.PosSemidef ∧ (∑ i, M i i)=1 ∧
      (∀ i j, Disjoint i.1 j.1 → M i j=0) ∧
      (∀ i j, 0 ≤ M i j) ∧ (largest:ℚ) < ∑ i, ∑ j, M i j := by
  classical
  obtain ⟨M,hP,hT,hD,hN,hS⟩ := certificate_split
  refine ⟨padded emb M, padded_psd emb hP, ?_, ?_, padded_nonnegative89 M hN, ?_⟩
  · rw [padded_trace]
    exact hT
  · intro i j hij
    apply padded_edge_zero emb M (fun a b : Actual => Disjoint a.1 b.1) _ i j hij
    intro a b h
    exact hD a b (disjoint_excludes a b h)
  · rw [padded_score]
    exact hS

theorem spectral_chvatal_prime_counterexample_89_real :
    Fintype.card Ground = 89 ∧ SpectralH92Families.downClosed family ∧
    ∅ ∉ rows ∧
    (∀ i : Ground, ((SpectralH92Families.star rows i).card : ℤ) ≤ largest) ∧
    (∃ i : Ground, ((SpectralH92Families.star rows i).card : ℤ) = largest) ∧
    ∃ M : Matrix Actual Actual ℚ,
      (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → realMatrix M i j = 0) ∧
      (∀ i j, 0 ≤ realMatrix M i j) ∧ (largest : ℝ) < ∑ i, ∑ j, realMatrix M i j := by
  obtain ⟨M,hpsd,htr,hdis,hentry,hgap⟩ := certificate_actual
  refine ⟨ground_size, family_down, ?_, ?_, ?_, M, real_psd_of_rat_psd M hpsd, ?_, ?_, ?_, ?_⟩
  · rw [rows]
    exact not_mem_erase _ _
  · intro i
    unfold largest SpectralH89.M
    exact_mod_cast all_stars i
  · obtain ⟨i,hi⟩ := max_attained
    refine ⟨i, ?_⟩
    unfold largest SpectralH89.M
    exact_mod_cast hi
  · unfold realMatrix
    exact_mod_cast htr
  · intro i j hij
    unfold realMatrix
    exact_mod_cast hdis i j hij
  · intro i j
    unfold realMatrix
    exact_mod_cast hentry i j
  · unfold realMatrix
    exact_mod_cast hgap

#print axioms SpectralH89.spectral_chvatal_prime_counterexample_89_real
end SpectralH89
