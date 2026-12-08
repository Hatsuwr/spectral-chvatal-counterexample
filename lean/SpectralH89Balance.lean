import SpectralH89Arithmetic
import SpectralH92Gram
import SpectralH92Bridge

open scoped BigOperators
open Finset SpectralH92Families SpectralH92
namespace SpectralH89

section Symmetry
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

@[simp] theorem toLeft_map_congr (e : Equiv.Perm A) (f : Equiv.Perm B)
    (s : Finset (A ⊕ B)) :
    (s.map (Equiv.sumCongr e f).toEmbedding).toLeft = s.toLeft.map e.toEmbedding := by
  ext x
  simp [mem_map_equiv]

@[simp] theorem toRight_map_congr (e : Equiv.Perm A) (f : Equiv.Perm B)
    (s : Finset (A ⊕ B)) :
    (s.map (Equiv.sumCongr e f).toEmbedding).toRight = s.toRight.map f.toEmbedding := by
  ext x
  simp [mem_map_equiv]

theorem invariant_sum {R : Type*} [AddCommMonoid R]
    (D : Finset (Finset A)) (e : Equiv.Perm A)
    (hD : ∀ S : Finset A, S ∈ D ↔ S.map e.toEmbedding ∈ D)
    (v : Finset A → A → R) (hv : ∀ S x, v S x = v (S.map e.toEmbedding) (e x)) (i : A) :
    (∑ S ∈ D, v S i) = ∑ S ∈ D, v S (e i) := by
  apply sum_equiv e.finsetCongr
  · intro S
    simpa only [Equiv.finsetCongr_apply] using hD S
  · intro S _
    exact hv S i

theorem ind_map_self (e : Equiv.Perm A) (S : Finset A) (i : A) :
    ind S i = ind (S.map e.toEmbedding) (e i) := by
  simp [ind, mem_map_equiv]

end Symmetry

theorem tag_congr (e f : Equiv.Perm Half) (S : Finset Tag) :
    S ∈ tags ↔ S.map (Equiv.sumCongr e f).toEmbedding ∈ tags := by
  simp

theorem tag_swap (S : Finset Tag) :
    S ∈ tags ↔ S.map (Equiv.sumComm Half Half).toEmbedding ∈ tags := by
  simp [or_comm]

theorem tag_transitive (i j : Tag) :
    ∃ e : Equiv.Perm Tag, e i = j ∧
      ∀ S : Finset Tag, S ∈ tags ↔ S.map e.toEmbedding ∈ tags := by
  have hcomp (e f : Equiv.Perm Tag)
      (he : ∀ S : Finset Tag, S ∈ tags ↔ S.map e.toEmbedding ∈ tags)
      (hf : ∀ S : Finset Tag, S ∈ tags ↔ S.map f.toEmbedding ∈ tags) :
      ∀ S : Finset Tag, S ∈ tags ↔ S.map (e.trans f).toEmbedding ∈ tags := by
    intro S
    simpa [Finset.map_map] using (he S).trans (hf (S.map e.toEmbedding))
  rcases i with i | i <;> rcases j with j | j
  · let e := Equiv.sumCongr (Equiv.swap i j) (Equiv.refl Half)
    exact ⟨e, by simp [e], tag_congr _ _⟩
  · let e := Equiv.sumCongr (Equiv.refl Half) (Equiv.swap i j)
    exact ⟨(Equiv.sumComm Half Half).trans e, by simp [e],
      hcomp _ _ tag_swap (tag_congr _ _)⟩
  · let e := Equiv.sumCongr (Equiv.swap i j) (Equiv.refl Half)
    exact ⟨(Equiv.sumComm Half Half).trans e, by simp [e],
      hcomp _ _ tag_swap (tag_congr _ _)⟩
  · let e := Equiv.sumCongr (Equiv.refl Half) (Equiv.swap i j)
    exact ⟨e, by simp [e], tag_congr _ _⟩

theorem tag_weight_balanced (w : ℕ → ℚ) (i j : Tag) :
    (∑ S ∈ tags, ind S i * w S.card) = ∑ S ∈ tags, ind S j * w S.card := by
  obtain ⟨e,he,hD⟩ := tag_transitive i j
  rw [← he]
  exact invariant_sum tags e hD (fun S x => ind S x * w S.card)
    (fun S x => by dsimp; rw [card_map, ← ind_map_self]) i

def tagRows : Finset (Finset Tag) := tags.erase ∅

theorem tagRows_balanced (i j : Tag) :
    (∑ s : ↥tagRows, ind s.1 i / (s.1.card : ℚ)) =
      ∑ s : ↥tagRows, ind s.1 j / (s.1.card : ℚ) := by
  obtain ⟨e,he,hD⟩ := tag_transitive i j
  have hrow : ∀ S : Finset Tag, S ∈ tagRows ↔ S.map e.toEmbedding ∈ tagRows := by
    intro S
    simp only [tagRows, mem_erase, ← hD S]
    simp [map_eq_empty]
  rw [← he]
  change (∑ s ∈ tagRows.attach, ind s.1 i / (s.1.card : ℚ)) =
    ∑ s ∈ tagRows.attach, ind s.1 (e i) / (s.1.card : ℚ)
  rw [Finset.sum_attach tagRows (fun S => ind S i / (S.card : ℚ)),
      Finset.sum_attach tagRows (fun S => ind S (e i) / (S.card : ℚ))]
  exact invariant_sum tagRows e hrow (fun S x => ind S x / (S.card : ℚ))
    (fun S x => by dsimp; rw [card_map, ← ind_map_self]) i


#print axioms SpectralH89.tagRows_balanced
end SpectralH89
