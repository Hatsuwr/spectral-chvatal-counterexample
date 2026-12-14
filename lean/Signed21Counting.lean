import Signed21Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

/-! Count the actual faces by splitting into products of uniform layers.
The same decomposition counts the stars, using the ten-set incidence
condition only for an old point. -/

namespace Signed21

open Finset
open scoped BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

private def profile (f : Face) : ℕ × ℕ × ℕ := (f.1.card, f.2.1.card, f.2.2.card)

private def box := range 14 ×ˢ (range 5 ×ˢ range 4)

private theorem in_box (X : Finset Old) (f : Face) (hf : f ∈ family X) :
    profile f ∈ box := by
  have hi : f.1.card ≤ 13 := by simpa using card_le_univ f.1
  have hu : f.2.1.card ≤ 4 := by simpa using card_le_univ f.2.1
  simp only [family, mem_filter, mem_univ, true_and] at hf
  have hj : f.2.2.card < 4 := hf.1
  simp only [box, mem_product, mem_range, profile]
  exact ⟨Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hu, hj⟩

private def oldSlice (X : Finset Old) (i u j : ℕ) : Finset Old :=
  if j = 0 ∨ (i ≤ 6 ∧ u ≤ 2) ∨ (u = 0 ∧ i ≤ 9) then
    powersetCard i univ
  else if u = 0 ∧ i = 10 then X else ∅

private theorem mem_oldSlice (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (A : Old) (i u j : ℕ) :
    A ∈ oldSlice X i u j ↔
    A.card = i ∧ (j = 0 ∨ (i ≤ 6 ∧ u ≤ 2) ∨ (u = 0 ∧ (i ≤ 9 ∨ A ∈ X))) := by
  unfold oldSlice
  split
  · simp only [mem_powersetCard, subset_univ, true_and]
    omega
  · split
    · constructor
      · intro hA
        exact ⟨by have := ht A hA; omega, Or.inr (Or.inr ⟨by omega, Or.inr hA⟩)⟩
      · intro h
        exact (h.2.resolve_left (by omega) |>.resolve_left (by omega)).2.resolve_left (by omega)
    · simp only [not_mem_empty, false_iff]
      intro h
      have hA := (h.2.resolve_left (by omega) |>.resolve_left (by omega))
      have hc := ht A (hA.2.resolve_left (by omega))
      omega

private theorem fiber (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (i u j : ℕ) (hj : j ∈ range 4) :
    ((family X).filter (fun f => profile f = (i, u, j))) =
      oldSlice X i u j ×ˢ (powersetCard u univ ×ˢ powersetCard j univ) := by
  ext ⟨A, U, B⟩
  simp only [family, mem_filter, mem_univ, true_and, profile, Prod.mk.injEq,
    mem_product, mem_powersetCard, subset_univ, mem_oldSlice X ht]
  by_cases ha : A.card = i
  · by_cases hu : U.card = u
    · by_cases hb : B.card = j
      · simp [ha, hu, hb, mem_range.mp hj]
      · simp [hb]
    · simp [hu]
  · simp [ha]

private def oldNumber (i u j : ℕ) : ℕ :=
  if j = 0 ∨ (i ≤ 6 ∧ u ≤ 2) ∨ (u = 0 ∧ i ≤ 9) then Nat.choose 13 i
  else if u = 0 ∧ i = 10 then 169 else 0

private theorem old_card (X : Finset Old) (hn : X.card = 169) (i u j : ℕ) :
    (oldSlice X i u j).card = oldNumber i u j := by
  unfold oldSlice oldNumber
  split
  · simp [card_powersetCard]
  · split <;> simp [hn]

private theorem mult_eq (X : Finset Old) (hn : X.card = 169) (i u j : ℕ) :
    (oldSlice X i u j ×ˢ (powersetCard u (univ : Finset (Fin 4)) ×ˢ
      powersetCard j (univ : Finset (Fin 4)))).card = mult i u j := by
  rw [card_product, card_product, card_powersetCard, card_powersetCard, card_univ,
    Fintype.card_fin, old_card X hn, ← Nat.mul_assoc]
  rfl

theorem grouped (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (hn : X.card = 169) (g : ℕ → ℕ → ℕ → ℚ) :
    ∑ f ∈ family X, g f.1.card f.2.1.card f.2.2.card =
      ∑ i ∈ range 14, ∑ u ∈ range 5, ∑ j ∈ range 4, (mult i u j : ℚ) * g i u j := by
  refine (sum_fiberwise_of_maps_to' (in_box X) (fun b => g b.1 b.2.1 b.2.2)).symm.trans ?_
  rw [box, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j hj => ?_
  rw [sum_const, nsmul_eq_mul, fiber X ht i u j hj, mult_eq X hn]

attribute [local irreducible] family in
private theorem count_by_profile (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (P : Face → Prop) [DecidablePred P] :
    ((family X).filter P).card =
      ∑ i ∈ range 14, ∑ u ∈ range 5, ∑ j ∈ range 4,
        ((oldSlice X i u j ×ˢ (powersetCard u univ ×ˢ powersetCard j univ)).filter P).card := by
  have h : ((family X).filter P).toSet.MapsTo profile box := by
    intro f hf
    change f ∈ (family X).filter P at hf
    rw [mem_filter] at hf
    exact in_box X f hf.1
  rw [card_eq_sum_card_fiberwise h, box, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j hj => ?_
  rw [filter_comm, fiber X ht i u j hj]

theorem family_card (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (hn : X.card = 169) : (family X).card = 816274 := by
  have h := count_by_profile X ht (fun _ => True)
  simp only [filter_True, mult_eq X hn] at h
  rw [h]
  decide +kernel

private def marked (n k : ℕ) : ℕ := if k = 0 then 0 else Nat.choose (n - 1) (k - 1)

private theorem marked_card {n : ℕ} (p : Fin n) (k : ℕ) :
    ((powersetCard k univ).filter (fun A => p ∈ A)).card = marked n k := by
  cases k with
  | zero =>
    simp [marked]
    ext F
    simp
    intro he
    simp [he]
  | succ k =>
    have eq :
        (powersetCard (k+1) univ).filter (fun A => p ∈ A) =
          ((univ.erase p).powersetCard k).image (insert p) := by
      ext F
      simp only [mem_filter, mem_image, mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨hF, hp⟩
        refine ⟨F.erase p, ⟨erase_subset_erase _ (subset_univ F), ?_⟩, insert_erase hp⟩
        rw [card_erase_of_mem hp, hF, Nat.add_sub_cancel]
      · rintro ⟨G, ⟨hG, hg⟩, rfl⟩
        have hp : p ∉ G := fun h => (not_mem_erase p univ) (hG h)
        exact ⟨by rw [card_insert_of_not_mem hp, hg], mem_insert_self _ _⟩
    rw [eq, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ p),
      card_univ, Fintype.card_fin]
    · simp [marked]
    · intro A hA B hB heq
      have ha : p ∉ A := fun h => (not_mem_erase p univ) ((mem_powersetCard.mp hA).1 h)
      have hb : p ∉ B := fun h => (not_mem_erase p univ) ((mem_powersetCard.mp hB).1 h)
      simpa only [erase_insert ha, erase_insert hb] using
        congrArg (fun T : Finset (Fin n) => T.erase p) heq

private def oldMarked (i u j : ℕ) : ℕ :=
  if j = 0 ∨ (i ≤ 6 ∧ u ≤ 2) ∨ (u = 0 ∧ i ≤ 9) then marked 13 i
  else if u = 0 ∧ i = 10 then 130 else 0

private theorem old_marked_card (X : Finset Old)
    (hr : ∀ p : Fin 13, (X.filter (fun a => p ∈ a)).card = 130)
    (p : Fin 13) (i u j : ℕ) :
    ((oldSlice X i u j).filter (fun a => p ∈ a)).card = oldMarked i u j := by
  unfold oldSlice oldMarked
  split
  · exact marked_card p i
  · split
    · exact hr p
    · simp

theorem star_old (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (hr : ∀ p : Fin 13, (X.filter (fun a => p ∈ a)).card = 130) (p : Fin 13) :
    ((family X).filter (fun f => p ∈ f.1)).card = 342554 := by
  rw [count_by_profile X ht]
  simp only [filter_product_left (fun a : Old => p ∈ a), card_product, old_marked_card X hr,
    card_powersetCard, card_univ, Fintype.card_fin]
  decide +kernel

theorem star_aux (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (hn : X.card = 169) (p : Fin 4) :
    ((family X).filter (fun f => p ∈ f.2.1)).card = 294912 := by
  rw [count_by_profile X ht]
  simp only [filter_product_right (fun y : Finset (Fin 4) × Finset (Fin 4) => p ∈ y.1),
    filter_product_left (fun a : Finset (Fin 4) => p ∈ a),
    card_product, old_card X hn, marked_card, card_powersetCard, card_univ, Fintype.card_fin]
  decide +kernel

theorem star_special (X : Finset Old) (ht : ∀ a ∈ X, a.card = 10)
    (hn : X.card = 169) (p : Fin 4) :
    ((family X).filter (fun f => p ∈ f.2.2)).card = 342601 := by
  rw [count_by_profile X ht]
  simp only [filter_product_right (fun y : Finset (Fin 4) × Finset (Fin 4) => p ∈ y.2),
    filter_product_right (fun a : Finset (Fin 4) => p ∈ a),
    card_product, old_card X hn, marked_card, card_powersetCard, card_univ, Fintype.card_fin]
  decide +kernel

end Signed21
