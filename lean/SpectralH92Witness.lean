import SpectralH92Gram
import SpectralH92Bridge

open scoped BigOperators Matrix
open Finset

namespace SpectralH92

set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def x92 (s : Finset (Fin 11)) : (Fin 11 × Fin 11) ⊕ Bool → ℚ :=
  oldX 24576 s (z6 s.card : ℚ)

def y92 (s : Finset (Fin 11)) : Bool → ℚ :=
  oldY (y6 s.card : ℚ) (z6 s.card : ℚ)

theorem x92_norm (s : Finset (Fin 11)) :
    dot (x92 s) (x92 s) = 2 * (xNormSqAtRank s.card : ℚ) := by
  rw [x92, dot_oldX]
  simp [xNormSqAtRank, KN, scale]
  ring

theorem y92_norm (s : Finset (Fin 11)) :
    dot (y92 s) (y92 s) = (yNormSqAtRank s.card : ℚ) := by
  rw [y92, dot_oldY]
  simp [yNormSqAtRank, scale]
  ring

theorem old_match92 (s t : Finset (Fin 11)) (hd : Disjoint s t) :
    dot (x92 s) (x92 t) = 2 * dot (y92 s) (y92 t) := by
  by_cases hs : s.Nonempty
  · by_cases ht : t.Nonempty
    · have hh : s.card + t.card ≤ 11 := by
        rw [← Finset.card_union_of_disjoint hd]
        exact Finset.card_le_univ (s ∪ t)
      have hs' : s.card < 12 := by omega
      have ht' : t.card < 12 := by omega
      have hh' := disjoint_rank_identity (⟨s.card, hs'⟩ : Fin 12)
        (⟨t.card, ht'⟩ : Fin 12) hs.card_pos ht.card_pos hh
      have he : (y6 s.card : ℚ) * (y6 t.card : ℚ) =
          6*((s.card : ℚ)*(z6 t.card : ℚ) + (t.card : ℚ)*(z6 s.card : ℚ)) := by
        push_cast at hh' ⊢
        exact_mod_cast (by
          change (s.card : ℤ) * z6 t.card * 6 + (t.card : ℤ) * z6 s.card * 6 =
            y6 s.card * y6 t.card at hh'
          linarith only [hh'] :
          y6 s.card * y6 t.card = 6 * ((s.card : ℤ)*z6 t.card + (t.card : ℤ)*z6 s.card))
      exact old_match s t hd _ _ _ _ he
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp [x92, y92, dot_oldX, dot_oldY, z6, y6]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [x92, y92, dot_oldX, dot_oldY, z6, y6]

theorem baseScore_eq_sum_sq {C I : Type*} [Fintype C] [Fintype I]
    (x : C → I → ℚ) :
    baseScore x = ∑ k, (∑ i, x i k)^2 := by
  unfold baseScore dot
  calc
    (∑ i : C, (∑ j : C, (∑ k : I, (x i k * x j k)))) =
        ∑ i : C, (∑ k : I, (∑ j : C, (x i k * x j k))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ k : I, (∑ i : C, (∑ j : C, (x i k * x j k))) := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

theorem baseScore92 {C : Type*} [Fintype C] (old : C → Finset (Fin 11))
    (h : ∀ i j, (∑ a, ind (old a) i) = ∑ a, ind (old a) j) :
    baseScore (fun a => x92 (old a)) =
      2 * (∑ a, (xLastAtRank (old a).card : ℚ))^2 := by
  rw [baseScore_eq_sum_sq, Fintype.sum_sum_type]
  have hz (ij : Fin 11 × Fin 11) : (∑ a, x92 (old a) (Sum.inl ij)) = 0 := by
    change (∑ a, (24576 : ℚ) * (ind (old a) ij.1 - ind (old a) ij.2)) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, h ij.1 ij.2, sub_self, mul_zero]
  simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_add,
    Fintype.sum_bool]
  have ht (b : Bool) : (∑ a, x92 (old a) (Sum.inr b)) =
      ∑ a, (xLastAtRank (old a).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [x92, oldX, xLastAtRank, KN, scale]
  rw [ht, ht]
  ring

theorem tagTrace92 {D : Type*} [Fintype D] (tag : D → Finset (Fin 78))
    (h : ∀ i, (tag i).Nonempty) :
    tagTrace (fun i => tagVec (tag i)) =
      2 * ∑ i, (78 - ((tag i).card : ℚ)) / ((tag i).card : ℚ) := by
  rw [tagTrace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dot_tagVec]
  simp only [Finset.inter_self, Fintype.card_fin, Nat.cast_ofNat]
  have hn : ((tag i).card : ℚ) ≠ 0 := by exact_mod_cast (h i).card_ne_zero
  field_simp
  ring


/-- Integration of the checked rank sums and rational vectors.
The hypotheses are concrete combinatorial facts about the two finite families. -/
theorem spectral92_from_family_fibers {C D : Type*} [Fintype C] [Fintype D]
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
      (largestProductStar : ℚ) < scoreQ M := by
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
  have hh := normalized_certificate
    (fun s => x92 (old s)) (fun s => y92 (old s)) (fun s => tagVec (tag s))
    disj (tagVec_center_of_balanced tag hTagBal) (by
      intro i j h
      rw [old_match92 _ _ h.1, tagVec_disjoint _ _ (hTagPos _) (hTagPos _) h.2]
      ring) (largestProductStar : ℚ) (by
      rw [hx,hy,hr,hq]
      have hp := vector_trace_positive
      unfold vectorTrace at hp
      linarith only [hp]) (by
      rw [hx,hy,hr,hj,hq]
      have g := (lt_div_iff₀ vector_trace_positive).mp rational_vector_score_exceeds_star
      unfold vectorTrace vectorObjective at g
      linarith only [g])
  obtain ⟨M,hM,htr,hdis,hobj⟩ := hh
  exact ⟨M,hM,htr,fun i j hi hj => hdis i j ⟨hi,hj⟩,hobj⟩

#print axioms SpectralH92.spectral92_from_family_fibers

end SpectralH92
