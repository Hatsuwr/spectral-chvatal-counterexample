import SpectralH92Witness
import SpectralH92Families
import SpectralH92Tag
import SpectralH92Transport

namespace SpectralH92
open scoped BigOperators Matrix
open Finset SpectralH92Families
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

abbrev BaseRow := BaseIndex
abbrev TagRow := TagIndex

theorem tag_sets_coincide : tagFamily.erase ∅ = nonemptyTagRows := by
  ext s
  simp [mem_nonemptyTagRows, tagFamily, mem_cutoffOn, Finset.card_pos, Finset.nonempty_iff_ne_empty, and_comm]

theorem base_rank_fiber_subtype (i : ℕ) :
    (((Finset.univ : Finset BaseRow).filter (fun v => v.1.toLeft.card = i)).card : ℤ) =
      (Nat.choose 11 i : ℤ) * mult i := by
  change (((baseFamily.attach).filter (fun v => v.1.toLeft.card = i)).card : ℤ) = _
  rw [Finset.filter_attach (fun v : Finset BaseGround => v.toLeft.card = i),
    Finset.card_map, Finset.card_attach]
  rw [old_rank_count]
  by_cases hi : i ≤ 4
  · rw [if_pos hi]
    simp [mult, hi, mul_comm]
  · rw [if_neg hi]
    simp [mult, hi]

theorem old_balanced_subtype (i j : Fin 11) :
    (∑ a : BaseRow, ind a.1.toLeft i) = ∑ a : BaseRow, ind a.1.toLeft j := by
  change (∑ a ∈ baseFamily.attach, ind a.1.toLeft i) =
    ∑ a ∈ baseFamily.attach, ind a.1.toLeft j
  rw [Finset.sum_attach baseFamily (fun a => ind a.toLeft i),
      Finset.sum_attach baseFamily (fun a => ind a.toLeft j)]
  have hi (k : Fin 11) : (∑ a ∈ baseFamily, ind a.toLeft k) = 1728 := by
    simp only [ind, Finset.mem_toLeft, Finset.sum_boole]
    change ((SpectralH92Families.star baseFamily (Sum.inl k)).card : ℚ) = 1728
    rw [old_stars_kernel]
    norm_num
  rw [hi i, hi j]

theorem tag_rank_fiber_subtype (i : ℕ) (hi : i < 33) :
    ((Finset.univ : Finset TagRow).filter (fun s => s.1.card - 1 = i)).card =
      Nat.choose 78 (i + 1) := by
  change (((tagFamily.erase ∅).attach).filter (fun s => s.1.card - 1 = i)).card = _
  rw [Finset.filter_attach (fun s : Finset (Fin 78) => s.card - 1 = i),
    Finset.card_map, Finset.card_attach, tag_sets_coincide]
  exact nonempty_tag_rank_fiber i hi

theorem tag_balanced_subtype (i j : Fin 78) :
    (∑ a : TagRow, ind a.1 i / (a.1.card : ℚ)) =
      ∑ a : TagRow, ind a.1 j / (a.1.card : ℚ) := by
  change (∑ a ∈ (tagFamily.erase ∅).attach, ind a.1 i / (a.1.card : ℚ)) =
    ∑ a ∈ (tagFamily.erase ∅).attach, ind a.1 j / (a.1.card : ℚ)
  rw [Finset.sum_attach (tagFamily.erase ∅) (fun a => ind a i / (a.card : ℚ)),
      Finset.sum_attach (tagFamily.erase ∅) (fun a => ind a j / (a.card : ℚ)),
      tag_sets_coincide]
  have h := tag_diff_centered i j
  simp only [tagDiff, sub_div, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

theorem spectral92_split_certificate :
    ∃ M : Matrix (BaseRow × TagRow) (BaseRow × TagRow) ℚ,
      M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ i j, Disjoint i.1.1.toLeft j.1.1.toLeft → Disjoint i.2.1 j.2.1 → M i j = 0) ∧
      (largestProductStar : ℚ) < scoreQ M := by
  apply spectral92_from_family_fibers (fun s : BaseRow => s.1.toLeft) (fun s : TagRow => s.1)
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

#print axioms SpectralH92.spectral92_split_certificate
end SpectralH92
