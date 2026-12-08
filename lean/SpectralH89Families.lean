import SpectralH89TagStars
open scoped BigOperators
open Finset SpectralH92Families
namespace SpectralH89
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 3800
set_option maxHeartbeats 1000000

abbrev Old := Fin 13
abbrev Helper := Fin 4
abbrev Base := Old ⊕ Helper
abbrev Ground := Base ⊕ Tag

def shallow : Finset (Finset Helper) :=
  univ.filter (fun s => s ≠ ({0,2,3} : Finset Helper) ∧ s ≠ {1,2,3} ∧ s ≠ univ)
def deep : Finset (Finset Helper) := {∅, {0}, {1}}
def extra : Finset (Finset Helper) := shallow \ deep
def oldAll : Finset (Finset Old) := cutoffOn univ 13
def oldLow : Finset (Finset Old) := cutoffOn univ 5
def base : Finset (Finset Base) :=
  univ.filter (fun s => s.toRight ∈ if s.toLeft.card ≤ 5 then shallow else deep)

private theorem shallow_down : downClosed shallow := by
  unfold downClosed
  decide +kernel
private theorem deep_down : downClosed deep := by
  unfold downClosed
  decide +kernel
private theorem deep_sub : deep ⊆ shallow := by decide +kernel
private theorem helpers_data :
    deep.card = 3 ∧ extra.card = 10 ∧
    ∀ x : Helper, ((star deep x).card = if x.val ≤ 1 then 1 else 0) ∧
      (star extra x).card = 5 := by decide +kernel

@[simp] theorem mem_base (S : Finset Base) :
    S ∈ base ↔ S.toRight ∈ if S.toLeft.card ≤ 5 then shallow else deep := by simp [base]

theorem base_down : downClosed base := by
  intro F G hF hGF
  rw [mem_base] at hF ⊢
  have h := card_le_card (toLeft_subset_toLeft hGF)
  have hR := toRight_subset_toRight hGF
  by_cases hf : F.toLeft.card ≤ 5
  · rw [if_pos hf] at hF
    rw [if_pos (h.trans hf)]
    exact shallow_down hF hR
  · rw [if_neg hf] at hF
    by_cases hg : G.toLeft.card ≤ 5
    · rw [if_pos hg]
      exact deep_sub (deep_down hF hR)
    · rw [if_neg hg]
      exact deep_down hF hR

theorem base_split :
    base = joinFamilies oldAll deep ∪ joinFamilies oldLow extra := by
  ext S
  have h : S.toLeft.card ≤ 13 := by simpa using card_le_univ S.toLeft
  by_cases hs : S.toLeft.card ≤ 5
  · simp only [mem_base, if_pos hs, mem_union, mem_joinFamilies, oldAll, oldLow,
      mem_cutoffOn, subset_univ, true_and, h, hs, extra, mem_sdiff]
    constructor
    · intro hh
      by_cases hx : S.toRight ∈ deep
      · exact Or.inl hx
      · exact Or.inr ⟨hh,hx⟩
    · rintro (hh | hh)
      · exact deep_sub hh
      · exact hh.1
  · simp [mem_base, hs, oldAll, oldLow, mem_cutoffOn, h, mem_joinFamilies]

attribute [local irreducible] oldAll oldLow deep shallow extra in
private theorem split_disj :
    Disjoint (joinFamilies oldAll deep) (joinFamilies oldLow extra) := by
  rw [Finset.disjoint_left]
  intro F hF hG
  rw [mem_joinFamilies] at hF hG
  have hE : F.toRight ∈ extra := hG.2
  rw [extra, mem_sdiff] at hE
  exact hE.2 hF.2

theorem base_rank_exact (j : ℕ) :
    ((base.filter fun S => S.toLeft.card = j).card : ℤ) = baseRows j := by
  rw [base_split, filter_union,
    card_union_of_disjoint (split_disj.mono (filter_subset _ _) (filter_subset _ _)),
    rank_filter_join_left, rank_filter_join_left, join_card, join_card,
    oldAll, oldLow, rank_filter_cutoff, rank_filter_cutoff,
    helpers_data.1, helpers_data.2.1]
  by_cases h : j ≤ 5
  · have h' : j ≤ 13 := by omega
    simp [baseRows, mult, h, h', card_powersetCard]
    ring
  · by_cases h' : j ≤ 13
    · simp [baseRows, mult, h, h', card_powersetCard]
    · have hz := Nat.choose_eq_zero_of_lt (show 13 < j by omega)
      simp [baseRows, mult, h, h', hz]

private theorem card_oldAll : oldAll.card = 8192 := by
  rw [oldAll, cutoff_card, card_univ, Fintype.card_fin]
  decide +kernel
private theorem card_oldLow : oldLow.card = 2380 := by
  rw [oldLow, cutoff_card, card_univ, Fintype.card_fin]
  decide +kernel

theorem base_card : base.card = 48376 := by
  rw [base_split, card_union_of_disjoint split_disj, join_card, join_card,
    helpers_data.1, helpers_data.2.1, card_oldAll, card_oldLow]

private theorem old_star_all (x : Old) : (star oldAll x).card = 4096 := by
  change (star (cutoffOn (univ : Finset Old) (12+1)) x).card = _
  rw [cutoff_star_card (mem_univ x),
    card_univ, Fintype.card_fin]
  decide +kernel
private theorem old_star_low (x : Old) : (star oldLow x).card = 794 := by
  change (star (cutoffOn (univ : Finset Old) (4+1)) x).card = _
  rw [cutoff_star_card (mem_univ x),
    card_univ, Fintype.card_fin]
  decide +kernel

theorem base_star_old (x : Old) : (star base (Sum.inl x)).card = 20228 := by
  rw [base_split, star_union, card_union_of_disjoint (star_disjoint split_disj _),
    star_join_left, star_join_left, join_card, join_card,
    helpers_data.1, helpers_data.2.1, old_star_all, old_star_low]

theorem base_star_helper (x : Helper) : (star base (Sum.inr x)).card ≤ 20228 := by
  rw [base_split, star_union, card_union_of_disjoint (star_disjoint split_disj _),
    star_join_right, star_join_right, join_card, join_card,
    (helpers_data.2.2 x).1, (helpers_data.2.2 x).2, card_oldAll, card_oldLow]
  split <;> decide

def family : Finset (Finset Ground) := joinFamilies base tags
def rows : Finset (Finset Ground) := family.erase ∅

theorem ground_size : Fintype.card Ground = 89 := by decide
theorem family_down : downClosed family := join_down base_down tags_down

theorem all_stars (x : Ground) : (star rows x).card ≤ 20228 * 968543419931695548294 := by
  rw [rows, star_erase_empty]
  rcases x with (x | x) | x
  · rw [family, star_join_left, join_card, base_star_old, tags_card]
  · rw [family, star_join_left, join_card, tags_card]
    exact Nat.mul_le_mul_right _ (base_star_helper x)
  · rw [family, star_join_right, join_card, base_card, tag_stars_exact]
    decide

theorem max_attained :
    ∃ x : Ground, (star rows x).card = 20228 * 968543419931695548294 := by
  refine ⟨Sum.inl (Sum.inl 0), ?_⟩
  rw [rows, star_erase_empty, family, star_join_left, join_card, base_star_old, tags_card]

#print axioms SpectralH89.all_stars
#print axioms SpectralH89.max_attained
end SpectralH89
