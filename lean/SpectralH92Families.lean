/- The actual 92-point hereditary family and largest star. Lean 4.19.0 / Mathlib v4.19.0. No native_decide or sorry. -/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace SpectralH92Families

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def downClosed {α : Type*} (D : Finset (Finset α)) : Prop :=
  ∀ ⦃F G⦄, F ∈ D → G ⊆ F → G ∈ D

def cutoffOn {α : Type*} [DecidableEq α] (S : Finset α) (k : ℕ) :
    Finset (Finset α) :=
  (range (k+1)).biUnion (fun j => S.powersetCard j)

theorem mem_cutoffOn {α : Type*} [DecidableEq α]
    {S F : Finset α} {k : ℕ} : F ∈ cutoffOn S k ↔ F ⊆ S ∧ F.card ≤ k := by
  simp only [cutoffOn, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨j, hj, hS, hc⟩
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, hc⟩
    exact ⟨F.card, by omega, hS, rfl⟩

theorem cutoff_down {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) : downClosed (cutoffOn S k) := by
  intro F G hF hGF
  exact mem_cutoffOn.2 ⟨hGF.trans (mem_cutoffOn.1 hF).1,
    (card_le_card hGF).trans (mem_cutoffOn.1 hF).2⟩

theorem cutoff_card {α : Type*} [DecidableEq α]
    (S : Finset α) (k : ℕ) :
    (cutoffOn S k).card = ∑ j ∈ range (k+1), S.card.choose j := by
  unfold cutoffOn
  rw [card_biUnion (S.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp

def star {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (x : α) :
    Finset (Finset α) := D.filter (fun F => x ∈ F)

theorem cutoff_star_eq {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∈ S) (k : ℕ) :
    star (cutoffOn S (k+1)) x = (cutoffOn (S.erase x) k).image (insert x) := by
  ext F
  simp only [star, mem_filter, mem_image, mem_cutoffOn]
  constructor
  · rintro ⟨⟨hF, hcard⟩, hxF⟩
    refine ⟨F.erase x, ⟨?_, ?_⟩, insert_erase hxF⟩
    · intro a ha
      exact mem_erase.2 ⟨(mem_erase.1 ha).1, hF (mem_erase.1 ha).2⟩
    · rw [card_erase_of_mem hxF]
      omega
  · rintro ⟨G, ⟨hG, hg⟩, rfl⟩
    have hxG : x ∉ G := fun h => (not_mem_erase x S) (hG h)
    refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
    · exact insert_subset hx (hG.trans (erase_subset x S))
    · rw [card_insert_of_not_mem hxG]
      omega

theorem cutoff_star_card {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∈ S) (k : ℕ) :
    (star (cutoffOn S (k+1)) x).card =
      ∑ j ∈ range (k+1), (S.card-1).choose j := by
  rw [cutoff_star_eq hx, card_image_of_injOn, cutoff_card, card_erase_of_mem hx]
  intro A hA B hB hEq
  have ha : x ∉ A := fun h => (not_mem_erase x S) ((mem_cutoffOn.1 hA).1 h)
  have hb : x ∉ B := fun h => (not_mem_erase x S) ((mem_cutoffOn.1 hB).1 h)
  simpa only [erase_insert ha, erase_insert hb] using
    congrArg (fun T : Finset α => T.erase x) hEq

abbrev Old := Fin 11
abbrev Helper := Fin 3
abbrev BaseGround := Old ⊕ Helper
abbrev TagGround := Fin 78

def baseOK (F : Finset BaseGround) : Prop :=
  F.toRight = ∅ ∨
    (F.toLeft.card ≤ 4 ∧
      (F.toRight ⊆ ({0,1} : Finset Helper) ∨ F.toRight ⊆ ({2} : Finset Helper)))

instance (F : Finset BaseGround) : Decidable (baseOK F) := by
  unfold baseOK
  infer_instance

def baseFamily : Finset (Finset BaseGround) := univ.filter baseOK

theorem base_down : downClosed baseFamily := by
  intro F G hF hGF
  have hr := toRight_subset_toRight hGF
  have hl := toLeft_subset_toLeft hGF
  have h : baseOK F := (mem_filter.1 hF).2
  unfold baseOK at h
  apply mem_filter.2
  refine ⟨mem_univ _, ?_⟩
  unfold baseOK
  rcases h with h | ⟨hc, hh⟩
  · exact Or.inl (subset_empty.1 (h ▸ hr))
  · exact Or.inr ⟨(card_le_card hl).trans hc,
      hh.elim (fun h' => Or.inl (hr.trans h')) (fun h' => Or.inr (hr.trans h'))⟩

def tagFamily : Finset (Finset TagGround) := cutoffOn univ 33

theorem tag_down : downClosed tagFamily := cutoff_down _ _

theorem tag_size : tagFamily.card = 32139719038260738763842 := by
  rw [tagFamily, cutoff_card, card_univ, Fintype.card_fin]
  decide

theorem tag_stars (x : TagGround) :
    (star tagFamily x).card = 12925001728608683416446 := by
  rw [tagFamily, cutoff_star_card (mem_univ x) 32, card_univ, Fintype.card_fin]
  decide

def combine {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (Finset α × Finset β) ↪ Finset (α ⊕ β) :=
  ⟨fun s => s.1.disjSum s.2, fun _ _ h =>
    Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2⟩

def joinFamilies {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  (S ×ˢ T).map combine

theorem mem_joinFamilies {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset (Finset α)} {T : Finset (Finset β)} {F : Finset (α ⊕ β)} :
    F ∈ joinFamilies S T ↔ F.toLeft ∈ S ∧ F.toRight ∈ T := by
  simp only [joinFamilies, mem_map, mem_product]
  constructor
  · rintro ⟨⟨s,t⟩, ⟨hs,ht⟩, h⟩
    change s.disjSum t = F at h
    subst F
    simpa using And.intro hs ht
  · intro h
    refine ⟨(F.toLeft,F.toRight), h, ?_⟩
    exact toLeft_disjSum_toRight

theorem join_down {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset (Finset α)} {T : Finset (Finset β)}
    (hS : downClosed S) (hT : downClosed T) : downClosed (joinFamilies S T) := by
  intro F G hF hGF
  obtain ⟨hL,hR⟩ := mem_joinFamilies.1 hF
  exact mem_joinFamilies.2
    ⟨hS hL (toLeft_subset_toLeft hGF), hT hR (toRight_subset_toRight hGF)⟩

theorem star_join_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) (x : α) :
    star (joinFamilies S T) (Sum.inl x) = joinFamilies (star S x) T := by
  ext F
  simp [star, mem_joinFamilies, and_assoc, and_left_comm, and_comm]

theorem star_join_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) (x : β) :
    star (joinFamilies S T) (Sum.inr x) = joinFamilies S (star T x) := by
  ext F
  simp [star, mem_joinFamilies, and_assoc, and_left_comm, and_comm]

theorem join_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) :
    (joinFamilies S T).card = S.card * T.card := by
  simp [joinFamilies]

abbrev Ground := BaseGround ⊕ TagGround
def family : Finset (Finset Ground) := joinFamilies baseFamily tagFamily

theorem ground_size : Fintype.card Ground = 92 := by decide

theorem family_down : downClosed family := join_down base_down tag_down

def noHelper : Finset (Finset Helper) := {∅}
def nonemptyHelpers : Finset (Finset Helper) := {{0}, {1}, {0, 1}, {2}}

lemma helper_membership (T : Finset Helper) :
    (T ⊆ ({0, 1} : Finset Helper) ∨ T ⊆ ({2} : Finset Helper)) ↔
      T = ∅ ∨ T ∈ nonemptyHelpers := by
  revert T
  decide

def oldAll : Finset (Finset Old) := univ
def oldSmall : Finset (Finset Old) := cutoffOn univ 4

lemma base_split :
    baseFamily = joinFamilies oldAll noHelper ∪ joinFamilies oldSmall nonemptyHelpers := by
  ext F
  simp only [baseFamily, mem_filter, mem_univ, true_and, mem_union, mem_joinFamilies,
    oldAll, noHelper, mem_singleton, oldSmall, mem_cutoffOn, subset_univ, baseOK,
    helper_membership]
  tauto

lemma join_right_disjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S S' : Finset (Finset α)} {T T' : Finset (Finset β)} (h : Disjoint T T') :
    Disjoint (joinFamilies S T) (joinFamilies S' T') := by
  refine Finset.disjoint_left.mpr ?_
  intro F h0 h1
  exact Finset.disjoint_left.mp h (mem_joinFamilies.mp h0).2 (mem_joinFamilies.mp h1).2

lemma helper_split_disjoint :
    Disjoint (joinFamilies oldAll noHelper) (joinFamilies oldSmall nonemptyHelpers) :=
  join_right_disjoint (by decide : Disjoint noHelper nonemptyHelpers)

lemma star_union {α : Type*} [DecidableEq α] (A B : Finset (Finset α)) (x : α) :
    star (A ∪ B) x = star A x ∪ star B x := by
  exact filter_union _ _ _

lemma star_disjoint {α : Type*} [DecidableEq α] {A B : Finset (Finset α)}
    (h : Disjoint A B) (x : α) : Disjoint (star A x) (star B x) := by
  exact h.mono (filter_subset _ _) (filter_subset _ _)

lemma old_all_is_cutoff : oldAll = cutoffOn univ 11 := by
  ext F
  simp only [oldAll, mem_univ, mem_cutoffOn, subset_univ, true_and, true_iff]
  simpa using card_le_univ F

lemma old_all_card : oldAll.card = 2048 := by
  rw [old_all_is_cutoff, cutoff_card, card_univ, Fintype.card_fin]
  decide

lemma old_small_card : oldSmall.card = 562 := by
  rw [oldSmall, cutoff_card, card_univ, Fintype.card_fin]
  decide

lemma old_all_star (x : Old) : (star oldAll x).card = 1024 := by
  rw [old_all_is_cutoff, cutoff_star_card (mem_univ x) 10, card_univ, Fintype.card_fin]
  decide

lemma old_small_star (x : Old) : (star oldSmall x).card = 176 := by
  rw [oldSmall, cutoff_star_card (mem_univ x) 3, card_univ, Fintype.card_fin]
  decide

lemma base_size_kernel : baseFamily.card = 4296 := by
  rw [base_split, card_union_of_disjoint helper_split_disjoint, join_card, join_card,
      old_all_card, old_small_card]
  decide

lemma old_stars_kernel (x : Old) : (star baseFamily (Sum.inl x)).card = 1728 := by
  rw [base_split, star_union, card_union_of_disjoint (star_disjoint helper_split_disjoint _),
      star_join_left, star_join_left, join_card, join_card, old_all_star, old_small_star]
  decide

lemma helper_stars_kernel (x : Helper) : (star baseFamily (Sum.inr x)).card ≤ 1124 := by
  rw [base_split, star_union, card_union_of_disjoint (star_disjoint helper_split_disjoint _),
      star_join_right, star_join_right, join_card, join_card, old_all_card, old_small_card]
  revert x
  decide

theorem largest_star :
    (∀ x : Ground, (star family x).card ≤ 55537434498114556583918976) ∧
    (∃ x : Ground, (star family x).card = 55537434498114556583918976) := by
  constructor
  · intro x
    rcases x with (x | x) | x
    · rw [family, star_join_left, join_card, old_stars_kernel, tag_size]
    · rw [family, star_join_left, join_card, tag_size]
      have h := helper_stars_kernel x
      omega
    · rw [family, star_join_right, join_card, base_size_kernel, tag_stars]
      decide
  · refine ⟨Sum.inl (Sum.inl 0), ?_⟩
    rw [family, star_join_left, join_card, old_stars_kernel, tag_size]


theorem family_size : family.card = 4296 * 32139719038260738763842 := by
  rw [family, join_card, base_size_kernel, tag_size]

theorem rank_filter_cutoff {α : Type*} [DecidableEq α] (S : Finset α) (k j : ℕ) :
    (cutoffOn S k).filter (fun F => F.card = j) =
      if j ≤ k then S.powersetCard j else ∅ := by
  ext F
  by_cases h : j ≤ k
  · rw [if_pos h]
    simp only [mem_filter, mem_cutoffOn, mem_powersetCard]
    constructor
    · exact fun hF => ⟨hF.1.1, hF.2⟩
    · exact fun hF => ⟨⟨hF.1, hF.2 ▸ h⟩, hF.2⟩
  · rw [if_neg h]
    simp only [mem_filter, mem_cutoffOn, not_mem_empty, iff_false]
    exact fun hF => h (hF.2 ▸ hF.1.2)

theorem rank_filter_join_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) (j : ℕ) :
    (joinFamilies S T).filter (fun F => F.toLeft.card = j) =
      joinFamilies (S.filter (fun F => F.card = j)) T := by
  ext F
  simp [mem_joinFamilies, and_assoc, and_left_comm, and_comm]

theorem old_rank_count (j : ℕ) :
    (baseFamily.filter fun F => F.toLeft.card = j).card =
      (if j ≤ 4 then 5 else 1) * (11 : ℕ).choose j := by
  rw [base_split, filter_union]
  rw [card_union_of_disjoint
    (helper_split_disjoint.mono (filter_subset _ _) (filter_subset _ _))]
  rw [rank_filter_join_left, rank_filter_join_left, join_card, join_card]
  have h0 : oldAll.filter (fun F => F.card = j) = (univ : Finset Old).powersetCard j := by
    ext F
    simp only [oldAll, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  have hno : noHelper.card = 1 := by decide
  have hextra : nonemptyHelpers.card = 4 := by decide
  rw [h0, oldSmall, rank_filter_cutoff, hno, hextra, card_powersetCard, card_univ, Fintype.card_fin]
  by_cases h : j ≤ 4 <;> simp [h, card_powersetCard] <;> omega

theorem tag_rank_count (j : ℕ) :
    (tagFamily.filter fun F => F.card = j).card =
      if j ≤ 33 then (78 : ℕ).choose j else 0 := by
  rw [tagFamily, rank_filter_cutoff]
  by_cases h : j ≤ 33 <;> simp [h, card_powersetCard]

def nonemptyRows : Finset (Finset Ground) := family.erase ∅

theorem empty_not_a_row : (∅ : Finset Ground) ∉ nonemptyRows := not_mem_erase _ _

lemma star_erase_empty {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (x : α) :
    star (D.erase ∅) x = star D x := by
  ext F
  simp only [star, mem_filter, mem_erase]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · exact fun h => ⟨⟨ne_empty_of_mem h.2, h.1⟩, h.2⟩

theorem stars_unchanged (x : Ground) : star nonemptyRows x = star family x :=
  star_erase_empty family x

end SpectralH92Families


#print axioms SpectralH92Families.ground_size
#print axioms SpectralH92Families.family_down
#print axioms SpectralH92Families.largest_star
