import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import SpectralH92Arithmetic

open scoped BigOperators

namespace SpectralH92

theorem choose_eq_nat_choose (n k : Nat) : choose n k = n.choose k := by
  by_cases h : n < k
  · simp [choose, h, Nat.choose_eq_zero_of_lt h]
  · simp only [choose, gt_iff_lt, h, if_false]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (by omega), ← Nat.choose_succ_right_eq n k]
      simp

theorem fold_range_eq_sum (k : Nat) (f : Nat → Int) :
    (List.range k).foldl (fun a i => a + f i) 0 =
      ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp [ih]

theorem sumTo_eq_sum_range (k : Nat) (f : Nat → Int) :
    sumTo k f = ∑ i ∈ Finset.range (k + 1), f i :=
  fold_range_eq_sum (k + 1) f

theorem tagSize_choose_sum :
    tagSize = ∑ j ∈ Finset.range 34, (Nat.choose 78 j : Int) := by
  simp [tagSize, tagCount, sumTo_eq_sum_range, choose_eq_nat_choose]

theorem tagStar_choose_sum :
    tagStar = ∑ j ∈ Finset.range 33, (Nat.choose 77 j : Int) := by
  simp [tagStar, sumTo_eq_sum_range, choose_eq_nat_choose]

theorem baseSize_choose_sum :
    baseSize = ∑ j ∈ Finset.range 12, (Nat.choose 11 j : Int) * mult j := by
  simp [baseSize, baseRows, sumTo_eq_sum_range, choose_eq_nat_choose]

theorem baseStar_choose_sum :
    baseStar = ∑ j ∈ Finset.range 11, (Nat.choose 10 j : Int) * mult (j+1) := by
  simp [baseStar, sumTo_eq_sum_range, choose_eq_nat_choose]

def witnessScore : ℚ := (objectiveNum : ℚ) / (traceNum : ℚ)

theorem rational_witness_exceeds_star :
    (largestProductStar : ℚ) < witnessScore := by
  unfold witnessScore
  have h : (0 : ℚ) < (traceNum : ℚ) := by
    exact_mod_cast strict_gram_certificate.1
  apply (lt_div_iff₀ h).2
  exact_mod_cast witness_score_bounds.1

def tagHarmonic : ℚ :=
  ∑ i ∈ Finset.range 33,
    (Nat.choose 78 (i+1) : ℚ) * (78 - ((i+1 : Nat) : ℚ)) / ((i+1 : Nat) : ℚ)

theorem cast_harmonicNum :
    (harmonicNum : ℚ) = (harmonicDen : ℚ) * tagHarmonic := by
  simp only [harmonicNum, sumTo_eq_sum_range, Nat.reduceAdd, Int.cast_sum, Int.cast_mul,
    Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, tagHarmonic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 33 := Finset.mem_range.mp hi
  have hd : i + 1 ∣ harmonicDen := harmonic_clear ⟨i, hi'⟩
  rw [Nat.cast_div_charZero hd]
  simp only [tagCount, choose_eq_nat_choose, Int.cast_natCast]
  ring

def vectorTrace : ℚ := (A : ℚ) * (tagNonempty : ℚ) + (B : ℚ) * tagHarmonic

def vectorObjective : ℚ := (J : ℚ) * (tagNonempty : ℚ) ^ 2

theorem traceNum_scale :
    (traceNum : ℚ) = vectorTrace * (harmonicDen : ℚ) := by
  simp only [traceNum, Int.cast_add, Int.cast_mul, Int.cast_natCast, cast_harmonicNum,
    vectorTrace]
  ring

theorem objectiveNum_scale :
    (objectiveNum : ℚ) = vectorObjective * (harmonicDen : ℚ) := by
  simp [objectiveNum, vectorObjective]

theorem vector_trace_positive : 0 < vectorTrace := by
  have h : (0 : ℚ) < (traceNum : ℚ) := by exact_mod_cast strict_gram_certificate.1
  have hd : (0 : ℚ) < (harmonicDen : ℚ) := by exact_mod_cast harmonic_den_positive
  rw [traceNum_scale] at h
  exact (mul_pos_iff_of_pos_right hd).mp h

theorem rational_vector_score_exceeds_star :
    (largestProductStar : ℚ) < vectorObjective / vectorTrace := by
  have hh : (harmonicDen : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt harmonic_den_positive
  have h := rational_witness_exceeds_star
  unfold witnessScore at h
  rw [traceNum_scale, objectiveNum_scale, mul_div_mul_right _ _ hh] at h
  exact h

theorem concrete_rank_totals :
    (∑ i ∈ Finset.range 12, (Nat.choose 11 i : Int) * mult i * xNormSqAtRank i) = A ∧
    (∑ i ∈ Finset.range 12, (Nat.choose 11 i : Int) * mult i * yNormSqAtRank i) = B ∧
    (∑ i ∈ Finset.range 12, (Nat.choose 11 i : Int) * mult i * xLastAtRank i)^2 = J := by
  simpa only [sumTo_eq_sum_range, Nat.reduceAdd, baseRows, choose_eq_nat_choose] using
    explicit_vector_rank_total_evals

theorem sum_by_rank {ι R : Type*} [NonAssocSemiring R]
    (rows : Finset ι) (rank : ι → Nat) (bound : Nat) (f : Nat → R)
    (hrank : ∀ x ∈ rows, rank x < bound) :
    ∑ x ∈ rows, f (rank x) =
    ∑ i ∈ Finset.range bound, (((rows.filter (fun x => rank x = i)).card : Nat) : R) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to'
      (fun x hx => Finset.mem_range.mpr (hrank x hx)) f]
  simp only [Finset.sum_const, nsmul_eq_mul]

theorem rank_base_totals_from_fibers {ι : Type*}
    (rows : Finset ι) (rank : ι → Nat) (hrank : ∀ x ∈ rows, rank x < 12)
    (hcount : ∀ i < 12, ((rows.filter (fun x => rank x = i)).card : Int) =
      (Nat.choose 11 i : Int) * mult i) :
    (∑ x ∈ rows, xNormSqAtRank (rank x)) = A ∧
    (∑ x ∈ rows, yNormSqAtRank (rank x)) = B ∧
    (∑ x ∈ rows, xLastAtRank (rank x))^2 = J := by
  have transfer (f : Nat → Int) :
      (∑ x ∈ rows, f (rank x)) =
      (∑ i ∈ Finset.range 12, (Nat.choose 11 i : Int) * mult i * f i) := by
    rw [sum_by_rank rows rank 12 f hrank]
    exact Finset.sum_congr rfl (fun i hi => by rw [hcount i (Finset.mem_range.mp hi)])
  rw [transfer xNormSqAtRank, transfer yNormSqAtRank, transfer xLastAtRank]
  exact concrete_rank_totals

theorem tag_harmonic_from_fibers {ι : Type*}
    (rows : Finset ι) (rank : ι → Nat)
    (hrankPos : ∀ x ∈ rows, 0 < rank x)
    (hrankBound : ∀ x ∈ rows, rank x ≤ 33)
    (hcount : ∀ i < 33, (rows.filter (fun x => rank x - 1 = i)).card =
      Nat.choose 78 (i+1)) :
    (∑ x ∈ rows, (78 - (rank x : ℚ)) / (rank x : ℚ)) = tagHarmonic := by
  calc
    _ = ∑ x ∈ rows, (78 - ((rank x - 1 + 1 : Nat) : ℚ)) /
        ((rank x - 1 + 1 : Nat) : ℚ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Nat.sub_add_cancel (hrankPos x hx)]
    _ = _ := by
      rw [sum_by_rank rows (fun x => rank x - 1) 33
        (fun i => (78 - ((i+1 : Nat) : ℚ)) / ((i+1 : Nat) : ℚ)) (by
          intro x hx
          have hp := hrankPos x hx
          have hb := hrankBound x hx
          change rank x - 1 < 33
          omega)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcount i (Finset.mem_range.mp hi)]
      ring

end SpectralH92

#print axioms SpectralH92.choose_eq_nat_choose
#print axioms SpectralH92.rational_witness_exceeds_star

#print axioms SpectralH92.rational_vector_score_exceeds_star

#print axioms SpectralH92.rank_base_totals_from_fibers
#print axioms SpectralH92.tag_harmonic_from_fibers
