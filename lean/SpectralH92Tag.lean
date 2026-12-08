import SpectralH92Bridge
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace SpectralH92

def nonemptyTagRows : Finset (Finset (Fin 78)) :=
  (Finset.univ.powerset : Finset (Finset (Fin 78))).filter
    (fun s => 0 < s.card ∧ s.card ≤ 33)

theorem mem_nonemptyTagRows (s : Finset (Fin 78)) :
    s ∈ nonemptyTagRows ↔ 0 < s.card ∧ s.card ≤ 33 := by
  simp [nonemptyTagRows, Finset.mem_powerset]

theorem nonempty_tag_rank_fiber (i : Nat) (hi : i < 33) :
    (nonemptyTagRows.filter (fun s => s.card - 1 = i)).card =
      Nat.choose 78 (i + 1) := by
  have h :
      nonemptyTagRows.filter (fun s => s.card - 1 = i) =
        (Finset.univ : Finset (Fin 78)).powersetCard (i + 1) := by
    ext s
    simp only [Finset.mem_filter, mem_nonemptyTagRows, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    omega
  rw [h, Finset.card_powersetCard]
  simp

theorem concrete_tag_harmonic :
    (∑ s ∈ nonemptyTagRows, (78 - (s.card : ℚ)) / (s.card : ℚ)) = tagHarmonic := by
  apply tag_harmonic_from_fibers nonemptyTagRows Finset.card
  · exact fun s hs => ((mem_nonemptyTagRows s).mp hs).1
  · exact fun s hs => ((mem_nonemptyTagRows s).mp hs).2
  · exact nonempty_tag_rank_fiber

theorem concrete_tag_nonempty_count : (nonemptyTagRows.card : Int) = tagNonempty := by
  have hm : ∀ s ∈ nonemptyTagRows, s.card - 1 ∈ Finset.range 33 := by
    intro s hs
    have h := (mem_nonemptyTagRows s).mp hs
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.card_eq_sum_card_fiberwise hm
  rw [h, Nat.cast_sum, tagNonempty, tagSize_choose_sum,
    Finset.sum_range_succ' (fun i => (Nat.choose 78 i : Int)) 33]
  simp only [Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun i hi => by
    rw [nonempty_tag_rank_fiber i (Finset.mem_range.mp hi)])

def tagDiff (i j : Fin 78) (s : Finset (Fin 78)) : ℚ :=
  ((if i ∈ s then 1 else 0) - (if j ∈ s then 1 else 0)) / (s.card : ℚ)

theorem tag_diff_centered (i j : Fin 78) :
    ∑ s ∈ nonemptyTagRows, tagDiff i j s = 0 := by
  let e := (Equiv.swap i j).finsetCongr
  have hm (s : Finset (Fin 78)) : s ∈ nonemptyTagRows ↔ e s ∈ nonemptyTagRows := by
    simp [mem_nonemptyTagRows, e, Equiv.finsetCongr_apply]
  have hd (s : Finset (Fin 78)) : tagDiff i j s = -tagDiff i j (e s) := by
    simp only [tagDiff, e, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
      Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, Finset.card_map]
    rw [← neg_div, neg_sub]
  have hh := Finset.sum_equiv (s := nonemptyTagRows) (t := nonemptyTagRows)
    (f := tagDiff i j) (g := fun s => -tagDiff i j s) e hm (fun s _ => hd s)
  rw [Finset.sum_neg_distrib] at hh
  linear_combination (1 / 2 : ℚ) * hh

end SpectralH92

#print axioms SpectralH92.concrete_tag_harmonic

#print axioms SpectralH92.tag_diff_centered
