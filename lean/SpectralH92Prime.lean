import SpectralH92Real

/-! Entrywise nonnegativity of the explicit 92-point certificate.
The original Gram uses ordered pairs; their common factor of two is kept here. -/
open scoped BigOperators Matrix
open Finset

namespace SpectralH92
open SpectralH92Families

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem rank_y_nonnegative : ∀ s t : Fin 12,
    0 ≤ 4096 * y6 s.val * y6 t.val + z6 s.val * z6 t.val := by
  decide

theorem rank_old_gap : ∀ s t : Fin 12,
    0 ≤ (24576 : ℤ)^2 * 11 +
      24576 * ((s.val : ℤ) * z6 t.val + (t.val : ℤ) * z6 s.val) -
      4096 * y6 s.val * y6 t.val := by
  decide

private def rankIndex (s : Finset (Fin 11)) : Fin 12 :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩

theorem dot_y92_nonnegative (s t : Finset (Fin 11)) :
    0 ≤ dot (y92 s) (y92 t) := by
  rw [y92, y92, dot_oldY]
  have h := rank_y_nonnegative (rankIndex s) (rankIndex t)
  change (0 : ℤ) ≤ 4096 * y6 s.card * y6 t.card + z6 s.card * z6 t.card at h
  exact_mod_cast h

theorem dot_x92_ge_twice_y92 (s t : Finset (Fin 11)) :
    2 * dot (y92 s) (y92 t) ≤ dot (x92 s) (x92 t) := by
  by_cases hd : Disjoint s t
  · rw [old_match92 s t hd]
  rw [x92, x92, y92, y92, dot_oldX, dot_oldY]
  have hi : 1 ≤ (s ∩ t).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (fun he => hd (Finset.disjoint_iff_inter_eq_empty.mpr he)))
  have hc : (1 : ℚ) ≤ ((s ∩ t).card : ℚ) := by exact_mod_cast hi
  have h := rank_old_gap (rankIndex s) (rankIndex t)
  change (0 : ℤ) ≤ (24576 : ℤ)^2 * 11 +
    24576 * ((s.card : ℤ) * z6 t.card + (t.card : ℤ) * z6 s.card) -
    4096 * y6 s.card * y6 t.card at h
  have hr : (0 : ℚ) ≤ (24576 : ℚ)^2 * 11 +
    24576 * ((s.card : ℚ) * (z6 t.card : ℚ) + (t.card : ℚ) * (z6 s.card : ℚ)) -
    4096 * (y6 s.card : ℚ) * (y6 t.card : ℚ) := by exact_mod_cast h
  have hh : (0 : ℚ) ≤ (24576 : ℚ)^2 * 11 * (((s ∩ t).card : ℚ) - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hc)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  linarith only [hr,hh]

theorem dot_tagVec_ge_neg_two (s t : Finset (Fin 78)) (hs : s.Nonempty) (ht : t.Nonempty) :
    -2 ≤ dot (tagVec s) (tagVec t) := by
  rw [dot_tagVec]
  have hs' : (0 : ℚ) < (s.card : ℚ) := by exact_mod_cast hs.card_pos
  have ht' : (0 : ℚ) < (t.card : ℚ) := by exact_mod_cast ht.card_pos
  apply (le_div_iff₀ (mul_pos hs' ht')).mpr
  have hh : (0 : ℚ) ≤ (Fintype.card (Fin 78) : ℚ) * ((s ∩ t).card : ℚ) := by positivity
  linarith only [hh]

theorem witness_dot_nonnegative (s t : Finset (Fin 11)) (u v : Finset (Fin 78))
    (hu : u.Nonempty) (hv : v.Nonempty) :
    0 ≤ dot (x92 s) (x92 t) + dot (y92 s) (y92 t) * dot (tagVec u) (tagVec v) := by
  have h := mul_le_mul_of_nonneg_left (dot_tagVec_ge_neg_two u v hu hv) (dot_y92_nonnegative s t)
  linarith only [h, dot_x92_ge_twice_y92 s t]

section Normalization
variable {C D X Y Z : Type*} [Fintype C] [Fintype D] [Fintype X] [Fintype Y] [Fintype Z]

theorem normalized_certificate_prime (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ)
    (disj : C × D → C × D → Prop)
    (hc : ∀ k, ∑ s, q s k = 0)
    (hcancel : ∀ i j, disj i j → dot (x i.1) (x j.1) +
      dot (y i.1) (y j.1) * dot (q i.2) (q j.2) = 0)
    (hentry : ∀ i j : C × D, 0 ≤ dot (x i.1) (x j.1) +
      dot (y i.1) (y j.1) * dot (q i.2) (q j.2))
    (b : ℚ) (hpos : 0 < baseTrace x * (Fintype.card D : ℚ) + baseTrace y * tagTrace q)
    (hgap : b * (baseTrace x * (Fintype.card D : ℚ) + baseTrace y * tagTrace q)
      < baseScore x * (Fintype.card D : ℚ)^2) :
    ∃ M : Matrix (C × D) (C × D) ℚ, M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ i j, disj i j → M i j = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ b < scoreQ M := by
  let G := gram (productWitness x y q)
  have ht : 0 < traceQ G := by simpa only [G, product_trace] using hpos
  refine ⟨(traceQ G)⁻¹ • G, nonneg_smul_psd (gram_posSemidef _) (inv_nonneg.mpr ht.le), ?_, ?_, ?_, ?_⟩
  · change (∑ i, (traceQ G)⁻¹ * G i i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · intro i j hij
    change (traceQ G)⁻¹ * G i j = 0
    have hz : G i j = 0 := by
      change dot (prodVec _ _ _) (prodVec _ _ _) = 0
      rw [dot_prodVec]
      exact hcancel i j hij
    rw [hz, mul_zero]
  · intro i j
    change 0 ≤ (traceQ G)⁻¹ * G i j
    apply mul_nonneg (inv_nonneg.mpr ht.le)
    change 0 ≤ dot (prodVec _ _ _) (prodVec _ _ _)
    rw [dot_prodVec]
    exact hentry i j
  · change b < ∑ i, ∑ j, (traceQ G)⁻¹ * G i j
    simp_rw [← Finset.mul_sum]
    rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ ht]
    change b * traceQ G < scoreQ G
    simpa only [G, product_trace, product_score x y q hc] using hgap

end Normalization

theorem spectral92_prime_from_family_fibers {C D : Type*} [Fintype C] [Fintype D]
    (old : C → Finset (Fin 11)) (tag : D → Finset (Fin 78))
    (hBase : ∀ i < 12, (((Finset.univ : Finset C).filter
      (fun s => (old s).card = i)).card : ℤ) = (Nat.choose 11 i : ℤ) * mult i)
    (hTag : ∀ i < 33, ((Finset.univ : Finset D).filter
      (fun s => (tag s).card - 1 = i)).card = Nat.choose 78 (i+1))
    (hTagPos : ∀ s, (tag s).Nonempty) (hTagBound : ∀ s, (tag s).card ≤ 33)
    (hTagCount : (Fintype.card D : ℤ) = tagNonempty)
    (hOldBal : ∀ i j, (∑ a, ind (old a) i) = ∑ a, ind (old a) j)
    (hTagBal : ∀ i j, (∑ a, ind (tag a) i / ((tag a).card : ℚ)) =
      ∑ a, ind (tag a) j / ((tag a).card : ℚ)) :
    ∃ M : Matrix (C × D) (C × D) ℚ, M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ i j, Disjoint (old i.1) (old j.1) → Disjoint (tag i.2) (tag j.2) → M i j = 0) ∧
      (∀ i j, 0 ≤ M i j) ∧ (largestProductStar : ℚ) < scoreQ M := by
  have hb := rank_base_totals_from_fibers
    (Finset.univ : Finset C) (fun s => (old s).card) (by
      intro s _
      have hl := Finset.card_le_univ (old s)
      simp at hl
      change (old s).card < 12
      exact Nat.lt_succ_of_le hl) hBase
  have hhr := tag_harmonic_from_fibers
    (Finset.univ : Finset D) (fun s => (tag s).card)
    (fun s _ => (hTagPos s).card_pos) (fun s _ => hTagBound s) hTag
  have hx : baseTrace (fun s => x92 (old s)) = 2 * (A : ℚ) := by
    unfold baseTrace
    simp_rw [x92_norm, ← Finset.mul_sum, ← Int.cast_sum, hb.1]
  have hy : baseTrace (fun s => y92 (old s)) = (B : ℚ) := by
    unfold baseTrace
    simp_rw [y92_norm, ← Int.cast_sum, hb.2.1]
  have hj : baseScore (fun s => x92 (old s)) = 2 * (J : ℚ) := by
    rw [baseScore92 old hOldBal, ← Int.cast_sum, ← Int.cast_pow, hb.2.2]
  have hr : tagTrace (fun s => tagVec (tag s)) = 2 * tagHarmonic := by
    rw [tagTrace92 tag hTagPos, hhr]
  have hq : (Fintype.card D : ℚ) = (tagNonempty : ℚ) := by exact_mod_cast hTagCount
  let disj : C × D → C × D → Prop :=
    fun i j => Disjoint (old i.1) (old j.1) ∧ Disjoint (tag i.2) (tag j.2)
  have hh := normalized_certificate_prime
    (fun s => x92 (old s)) (fun s => y92 (old s)) (fun s => tagVec (tag s))
    disj (tagVec_center_of_balanced tag hTagBal) (by
      intro i j h
      rw [old_match92 _ _ h.1, tagVec_disjoint _ _ (hTagPos _) (hTagPos _) h.2]
      ring) (fun i j => witness_dot_nonnegative _ _ _ _ (hTagPos _) (hTagPos _)) (largestProductStar : ℚ) (by
      rw [hx,hy,hr,hq]
      have hp := vector_trace_positive
      unfold vectorTrace at hp
      linarith only [hp]) (by
      rw [hx,hy,hr,hj,hq]
      have g := (lt_div_iff₀ vector_trace_positive).mp rational_vector_score_exceeds_star
      unfold vectorTrace vectorObjective at g
      linarith only [g])
  obtain ⟨M,hM,htr,hdis,hentry,hobj⟩ := hh
  exact ⟨M,hM,htr,fun i j hi hj => hdis i j ⟨hi,hj⟩,hentry,hobj⟩

theorem spectral92_prime_split_certificate :
    ∃ M : Matrix (BaseRow × TagRow) (BaseRow × TagRow) ℚ,
      M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ i j, Disjoint i.1.1.toLeft j.1.1.toLeft → Disjoint i.2.1 j.2.1 → M i j = 0) ∧
      (∀ i j, 0 ≤ M i j) ∧ (largestProductStar : ℚ) < scoreQ M := by
  apply spectral92_prime_from_family_fibers (fun s : BaseRow => s.1.toLeft) (fun s : TagRow => s.1)
  · exact fun i _ => base_rank_fiber_subtype i
  · exact tag_rank_fiber_subtype
  · intro s
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp s.property).1
  · intro s
    exact ((mem_cutoffOn (S := (univ : Finset (Fin 78))) (k := 33)).mp
      (Finset.mem_erase.mp s.property).2).2
  · rw [Fintype.card_coe, tag_sets_coincide]
    exact concrete_tag_nonempty_count
  · exact old_balanced_subtype
  · exact tag_balanced_subtype

private theorem padded_nonnegative {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (e : U ↪ V) (M : Matrix U U ℚ) (hM : ∀ i j, 0 ≤ M i j) (a b : V) :
    0 ≤ padded e M a b := by
  classical
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i, rfl⟩ := ha
    by_cases hb : b ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hb
      rw [padded_range]
      exact hM i j
    · rw [padded_right_zero e M _ _ hb]
  · rw [padded_left_zero e M _ _ ha]

theorem spectral92_prime_certificate_actual :
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      M.PosSemidef ∧ (∑ i, M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → M i j = 0) ∧
      (∀ i j, 0 ≤ M i j) ∧ (largestProductStar : ℚ) < ∑ i, ∑ j, M i j := by
  obtain ⟨M,hP,hT,hD,hN,hS⟩ := spectral92_prime_split_certificate
  refine ⟨padded activeToGround M, padded_psd activeToGround hP, ?_, ?_, padded_nonnegative activeToGround M hN, ?_⟩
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
theorem spectral_chvatal_prime_counterexample_92 :
    Fintype.card Ground = 92 ∧ downClosed family ∧
    ∅ ∉ nonemptyRows ∧
    (∀ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) ≤ largestProductStar) ∧
    (∃ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) = largestProductStar) ∧
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      M.PosSemidef ∧ (∑ i, M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → M i j = 0) ∧
      (∀ i j, 0 ≤ M i j) ∧ (largestProductStar : ℚ) < ∑ i, ∑ j, M i j := by
  have hk := stated_example_counts.2.2.2.2
  refine ⟨ground_size, family_down, empty_not_a_row, ?_, ?_, spectral92_prime_certificate_actual⟩
  · intro i
    rw [stars_unchanged, hk]
    exact_mod_cast largest_star.1 i
  · obtain ⟨i,hi⟩ := largest_star.2
    refine ⟨i, ?_⟩
    rw [stars_unchanged, hk]
    exact_mod_cast hi

theorem spectral_chvatal_prime_counterexample_92_real :
    Fintype.card Ground = 92 ∧ downClosed family ∧
    ∅ ∉ nonemptyRows ∧
    (∀ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) ≤ largestProductStar) ∧
    (∃ i : Ground, ((SpectralH92Families.star nonemptyRows i).card : ℤ) = largestProductStar) ∧
    ∃ M : Matrix GroundIndex GroundIndex ℚ,
      (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → realMatrix M i j = 0) ∧
      (∀ i j, 0 ≤ realMatrix M i j) ∧ (largestProductStar : ℝ) < ∑ i, ∑ j, realMatrix M i j := by
  obtain ⟨hg,hf,he,hs,heq,M,hpsd,htr,hdis,hentry,hgap⟩ := spectral_chvatal_prime_counterexample_92
  refine ⟨hg,hf,he,hs,heq,M,real_psd_of_rat_psd M hpsd,?_ ,?_,?_,?_⟩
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

#print axioms SpectralH92.spectral_chvatal_prime_counterexample_92_real

end SpectralH92
