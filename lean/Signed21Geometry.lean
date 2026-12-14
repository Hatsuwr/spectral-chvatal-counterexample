import Signed21Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational rows for the signed example. At low old ranks subtract the
weighted mean on the active coordinates and set all other entries to zero.
At high old ranks retain the active entries and set the others to a common
weighted mean. This gives disjoint zeros without an overlap case table. -/

namespace Signed21

open Finset

theorem w_pos (c : Coord) : 0 < w c := by
  rcases c with x | (y | (z | z)) <;> norm_num [w, block]

private def tags (s : Finset (Fin 4)) : Finset (Fin 4) :=
  if s.card ≤ 1 then ∅ else if s.card = 2 then s else univ

private theorem tag_card (s : Finset (Fin 4)) : (tags s).card = tagCount s.card := by
  unfold tags tagCount
  split
  · exact card_empty
  split
  · assumption
  · simp

private theorem small_union {n : ℕ} {s t : Finset (Fin n)} (hd : Disjoint s t) :
    s.card + t.card ≤ n := by
  rw [← card_union_of_disjoint hd]
  simpa using card_le_univ (s ∪ t)

private theorem tags_disjoint {s t : Finset (Fin 4)} (hd : Disjoint s t) :
    Disjoint (tags s) (tags t) := by
  have hu := small_union hd
  by_cases hs : s.card ≤ 1
  · simp [tags, hs]
  by_cases ht : t.card ≤ 1
  · simp [tags, ht]
  have hs2 : s.card = 2 := by omega
  have ht2 : t.card = 2 := by omega
  simpa [tags, hs2, ht2] using hd

private def active (f : Face) : Finset Coord :=
  f.1.disjSum (f.2.1.disjSum (f.2.2.disjSum (tags f.2.2)))

private theorem active_disjoint {f g : Face} (hd : Disjoint f g) :
    Disjoint (active f) (active g) := by
  rw [Prod.disjoint_iff, Prod.disjoint_iff] at hd
  have hv := tags_disjoint hd.2.2
  rw [Finset.disjoint_left]
  rintro (i | (u | (z | z))) <;> simp only [active, inl_mem_disjSum, inr_mem_disjSum]
  · exact fun hi => Finset.disjoint_left.mp hd.1 hi
  · exact fun hu => Finset.disjoint_left.mp hd.2.1 hu
  · exact fun hz => Finset.disjoint_left.mp hd.2.2 hz
  · exact fun hz => Finset.disjoint_left.mp hv hz

private def wt (s : Finset Coord) := ∑ c ∈ s, w c
private def lin (s : Finset Coord) := ∑ c ∈ s, w c * h c
private def quad (s : Finset Coord) := ∑ c ∈ s, w c * (h c * h c)

private theorem active_wt (f : Face) :
    wt (active f) = mass f.1.card f.2.1.card f.2.2.card := by
  simp [wt, active, w, block, mass, moment, tag_card, add_assoc]

private theorem active_lin (f : Face) :
    lin (active f) = linear f.1.card f.2.1.card f.2.2.card := by
  simp [lin, active, w, h, block, linear, moment, tag_card, add_assoc]

private theorem active_quad (f : Face) :
    quad (active f) = energy f.1.card f.2.1.card f.2.2.card := by
  simp [quad, active, w, h, block, energy, moment, tag_card, add_assoc, pow_two]

private theorem total_wt : wt univ = 102 := by
  norm_num [wt, Fintype.sum_sum_type, w, block]

private theorem total_lin : lin univ = 0 := by
  norm_num [lin, Fintype.sum_sum_type, w, h, block]

theorem norm_h : dot w h h = 3574265741/356400000 := by
  norm_num [dot, Fintype.sum_sum_type, w, h, block]

private theorem wt_compl (s : Finset Coord) : wt sᶜ = 102 - wt s := by
  apply eq_sub_of_add_eq
  rw [add_comm, ← total_wt]
  exact sum_add_sum_compl s w

private theorem lin_compl (s : Finset Coord) : lin sᶜ = -lin s := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← total_lin]
  exact sum_add_sum_compl s (fun c => w c * h c)

private def avg (s : Finset Coord) : ℚ := lin s / wt s
private def low (s : Finset Coord) (c : Coord) : ℚ :=
  if c ∈ s then h c - avg s else 0
private def high (s : Finset Coord) (c : Coord) : ℚ :=
  if c ∈ s then h c else avg sᶜ

def row (f : Face) : Coord → ℚ :=
  if f.1.card ≤ 6 then low (active f) else high (active f)

private theorem centered (s : Finset Coord) : ∑ c ∈ s, w c * low s c = 0 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have hp : 0 < wt s := sum_pos (fun c _ => w_pos c) hs
  calc
    _ = ∑ c ∈ s, (w c * h c - w c * avg s) := by
      apply sum_congr rfl
      intro c hc
      simp [low, hc, mul_sub]
    _ = lin s - wt s * (lin s / wt s) := by
      rw [sum_sub_distrib, ← sum_mul]
      rfl
    _ = 0 := by rw [mul_div_cancel₀ _ hp.ne', sub_self]

private theorem low_sq (s : Finset Coord) :
    dot w (low s) (low s) = dot w (low s) h := by
  apply sub_eq_zero.mp
  calc
    _ = -avg s * ∑ c ∈ s, w c * low s c := by
      rw [dot, dot, ← sum_sub_distrib, mul_sum,
        ← Fintype.sum_ite_mem s (fun c => -avg s * (w c * low s c))]
      apply sum_congr rfl
      intro c _
      by_cases hc : c ∈ s <;> simp [low, hc]
      ring
    _ = 0 := by rw [centered, mul_zero]

private theorem high_sq (s : Finset Coord) :
    dot w (high s) (high s) = dot w (high s) h := by
  apply sub_eq_zero.mp
  calc
    _ = -avg sᶜ * ∑ c ∈ sᶜ, w c * low sᶜ c := by
      rw [dot, dot, ← sum_sub_distrib, mul_sum,
        ← Fintype.sum_ite_mem sᶜ (fun c => -avg sᶜ * (w c * low sᶜ c))]
      apply sum_congr rfl
      intro c _
      by_cases hc : c ∈ s <;> simp [high, low, hc]
      ring
    _ = 0 := by rw [centered, mul_zero]

theorem row_h (f : Face) : dot w (row f) (row f) = dot w (row f) h := by
  unfold row
  split
  · exact low_sq _
  · exact high_sq _

private theorem low_h (s : Finset Coord) :
    dot w (low s) h = quad s - (lin s)^2 / wt s := by
  calc
    _ = quad s - lin s * avg s := by
      rw [dot, quad, lin, sum_mul, ← sum_sub_distrib,
        ← Fintype.sum_ite_mem s (fun c => w c * (h c * h c) - w c * h c * avg s)]
      apply sum_congr rfl
      intro c _
      by_cases hc : c ∈ s <;> simp [low, hc]
      ring
    _ = _ := by rw [avg, ← mul_div_assoc, pow_two]

private theorem high_h (s : Finset Coord) :
    dot w (high s) h = quad s + (lin s)^2 / (102 - wt s) := by
  calc
    _ = quad s + lin sᶜ * avg sᶜ := by
      rw [dot, ← sum_add_sum_compl s, quad, lin, sum_mul]
      congr 1
      · apply sum_congr rfl
        intro c hc
        simp [high, hc]
      · apply sum_congr rfl
        intro c hc
        simp [high, mem_compl.mp hc]
        ring
    _ = _ := by rw [avg, ← mul_div_assoc, ← pow_two, lin_compl, neg_sq, wt_compl]

theorem row_sq (f : Face) :
    dot w (row f) (row f) = score f.1.card f.2.1.card f.2.2.card := by
  rw [row_h, row, score]
  split
  · rw [low_h, active_quad, active_lin, active_wt]
  · rw [high_h, active_quad, active_lin, active_wt]

private theorem low_disjoint {f g : Face} (hd : Disjoint f g) (hf : f.1.card ≤ 6) :
    dot w (row f) (row g) = 0 := by
  let k := if g.1.card ≤ 6 then 0 else avg (active g)ᶜ
  have off : ∀ c ∈ active f, row g c = k := by
    intro c hc
    have hg := Finset.disjoint_left.mp (active_disjoint hd) hc
    simp [row, k, low, high, hg, ite_apply]
  calc
    _ = (∑ c ∈ active f, w c * low (active f) c) * k := by
      rw [dot, row, if_pos hf, sum_mul,
        ← Fintype.sum_ite_mem (active f) (fun c => w c * low (active f) c * k)]
      apply sum_congr rfl
      intro c _
      by_cases hc : c ∈ active f
      · rw [if_pos hc, off c hc, mul_assoc]
      · simp [low, hc]
    _ = 0 := by rw [centered, zero_mul]

theorem row_disjoint (f g : Face) (hd : Disjoint f g) : dot w (row f) (row g) = 0 := by
  by_cases hf : f.1.card ≤ 6
  · exact low_disjoint hd hf
  have hu := small_union (Prod.disjoint_iff.mp hd).1
  have hg : g.1.card ≤ 6 := by omega
  rw [← low_disjoint hd.symm hg, dot, dot]
  exact sum_congr rfl fun c _ => by rw [mul_comm (row f c)]

end Signed21
