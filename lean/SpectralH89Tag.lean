import SpectralH92Families

open scoped BigOperators
open Finset SpectralH92Families
namespace SpectralH89
set_option maxRecDepth 4000

abbrev Half := Fin 36
abbrev Tag := Half ⊕ Half

def cut : Finset (Finset Tag) := cutoffOn univ 32
def top : Finset (Finset Tag) :=
  ((univ : Finset Tag).powersetCard 33).filter
    (fun F => 23 ≤ F.toLeft.card ∨ 23 ≤ F.toRight.card)
def tags : Finset (Finset Tag) := cut ∪ top

@[simp] theorem mem_top (F : Finset Tag) :
    F ∈ top ↔ F.card = 33 ∧ (23 ≤ F.toLeft.card ∨ 23 ≤ F.toRight.card) := by
  simp [top, mem_powersetCard]

@[simp] theorem mem_tags (F : Finset Tag) :
    F ∈ tags ↔ F.card ≤ 32 ∨ (F.card = 33 ∧ (23 ≤ F.toLeft.card ∨ 23 ≤ F.toRight.card)) := by
  simp [tags, cut, mem_cutoffOn]

theorem tags_down : downClosed tags := by
  intro F G hF hGF
  rw [mem_tags] at hF ⊢
  have hle := card_le_card hGF
  rcases hF with hF | hF
  · exact Or.inl (hle.trans hF)
  · by_cases h : G.card ≤ 32
    · exact Or.inl h
    · have heq : G.card = F.card := by omega
      rw [eq_of_subset_of_card_le hGF heq.ge]
      exact Or.inr hF

private def side (k : ℕ) : Finset (Finset Half) :=
  (univ : Finset Half).powersetCard k

theorem top_fiber (k : ℕ) (hk : k ≤ 33) :
    (top.filter fun F => F.toLeft.card = k) =
      if 23 ≤ k ∨ 23 ≤ 33-k then joinFamilies (side k) (side (33-k)) else ∅ := by
  ext F
  have he := card_toLeft_add_card_toRight (u := F)
  by_cases hp : 23 ≤ k ∨ 23 ≤ 33-k
  · rw [if_pos hp]
    simp only [mem_filter, mem_top, mem_joinFamilies, side, mem_powersetCard,
      subset_univ, true_and]
    omega
  · rw [if_neg hp]
    simp only [mem_filter, mem_top, not_mem_empty, iff_false]
    rintro ⟨⟨hcard, hd⟩, hleft⟩
    apply hp
    rcases hd with hL | hR
    · exact Or.inl (hleft ▸ hL)
    · exact Or.inr (by omega)

def topCount : ℕ := ∑ k ∈ range 34,
    if 23 ≤ k ∨ 23 ≤ 33-k then (36 : ℕ).choose k * (36 : ℕ).choose (33-k) else 0

theorem card_top_formula : top.card = topCount := by
  have maps : ∀ F ∈ top, F.toLeft.card ∈ range 34 := by
    intro F hF
    have h := (mem_top F).mp hF
    exact mem_range.mpr (lt_of_le_of_lt ((card_toLeft_le (u := F)).trans_eq h.1) (by decide))
  rw [topCount, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro k hk
  rw [top_fiber k (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))]
  split <;> simp [join_card, side]

theorem card_top_exact : top.card = 1451414231695802640 := by
  rw [card_top_formula]
  decide +kernel

theorem tag_rank_exact (j : ℕ) :
    (tags.filter fun F => F.card = j).card =
      if j ≤ 32 then (72 : ℕ).choose j else if j = 33 then topCount else 0 := by
  by_cases h : j ≤ 32
  · rw [if_pos h]
    have hEq : tags.filter (fun F => F.card = j) = (univ : Finset Tag).powersetCard j := by
      ext F
      simp only [mem_filter, mem_tags, mem_powersetCard, subset_univ, true_and]
      omega
    rw [hEq, card_powersetCard, card_univ, Fintype.card_sum, Fintype.card_fin]
  · rw [if_neg h]
    by_cases h' : j = 33
    · subst j
      rw [if_pos rfl, ← card_top_formula]
      have hEq : tags.filter (fun F => F.card = 33) = top := by
        ext F
        simp only [mem_filter, mem_tags, mem_top]
        constructor
        · rintro ⟨hF, hc⟩
          rcases hF with hF | hF
          · omega
          · exact hF
        · intro hF
          exact ⟨Or.inr hF,hF.1⟩
      rw [hEq]
    · rw [if_neg h']
      have hEq : tags.filter (fun F => F.card = j) = ∅ := by
        ext F
        simp only [mem_filter, mem_tags, not_mem_empty, iff_false]
        rintro ⟨hF, he⟩
        rcases hF with hF | hF
        · omega
        · exact h' (he.symm.trans hF.1)
      simp [hEq]

theorem tags_card : tags.card = 968543419931695548294 := by
  have hs : ∀ F ∈ tags, F.card ∈ range 34 := by
    intro F hF
    have h := (mem_tags F).mp hF
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hs]
  simp_rw [tag_rank_exact]
  decide +kernel

#print axioms SpectralH89.card_top_exact
#print axioms SpectralH89.tags_card
end SpectralH89
