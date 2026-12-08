import SpectralH89Balance
open scoped BigOperators
open Finset SpectralH92
namespace SpectralH89
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
attribute [local irreducible] tags

def harmonic : ℚ := ∑ i ∈ range 33,
  (Ntag (i+1) : ℚ)*(72-(i+1:ℕ) : ℚ)/(i+1:ℕ)

theorem Hpos : 0 < H := by decide +kernel
theorem Hdiv : ∀ i : Fin 33, i.val+1 ∣ H := by decide +kernel

theorem Hnum_cast : (Hnum : ℚ) = (H : ℚ) * harmonic := by
  unfold Hnum harmonic
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : i+1 ∣ H := Hdiv ⟨i,mem_range.mp hi⟩
  have hn : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
  have hdiv : ((H/(i+1):ℕ) : ℚ)*((i+1:ℕ):ℚ) = (H:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [(eq_div_iff hn).mpr hdiv]
  ring

theorem tagRows_count : (Fintype.card ↥tagRows : ℚ) = (P : ℚ) := by
  have hmem : (∅ : Finset Tag) ∈ tags := (mem_tags _).mpr (Or.inl (by simp))
  rw [Fintype.card_coe]
  change (((tags.erase ∅).card : ℕ) : ℚ) = (P : ℚ)
  rw [card_erase_of_mem hmem, tags_card]
  norm_num [P,M]

theorem tagRows_rank (i : ℕ) :
    (tagRows.filter (fun S => S.card - 1 = i)).card = Ntag (i+1) := by
  have hEq : tagRows.filter (fun S => S.card - 1 = i) =
      tags.filter (fun S => S.card = i+1) := by
    ext S
    change S ∈ (tags.erase ∅).filter (fun S => S.card - 1 = i) ↔ _
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hS,hT⟩,hC⟩
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
      exact ⟨hT, by omega⟩
    · rintro ⟨hT,hC⟩
      refine ⟨⟨?_,hT⟩,by omega⟩
      exact nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  rw [hEq, tag_rank_exact, Ntag]

theorem tagRows_card_pos (s : ↥tagRows) : s.1.Nonempty :=
  nonempty_iff_ne_empty.mpr ((mem_erase.mp (show s.1 ∈ tags.erase ∅ from s.2)).1)

theorem tag_harmonic :
    (∑ s : ↥tagRows, (72-(s.1.card : ℚ))/(s.1.card : ℚ)) = harmonic := by
  change (∑ s ∈ tagRows.attach, (72-(s.1.card : ℚ))/(s.1.card : ℚ)) = _
  rw [Finset.sum_attach tagRows (fun s => (72-(s.card : ℚ))/(s.card : ℚ))]
  have hp (s : Finset Tag) (hs : s ∈ tagRows) : 0 < s.card :=
    (tagRows_card_pos ⟨s,hs⟩).card_pos
  have hb (s : Finset Tag) (hs : s ∈ tagRows) : s.card-1 < 33 := by
    have h := (mem_tags _).mp (mem_erase.mp (show s ∈ tags.erase ∅ from hs)).2
    omega
  have he (s : Finset Tag) (hs : s ∈ tagRows) : s.card-1+1 = s.card :=
    Nat.sub_add_cancel (hp s hs)
  calc
    _ = ∑ s ∈ tagRows, (72-((s.card-1+1:ℕ):ℚ))/((s.card-1+1:ℕ):ℚ) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [he s hs]
    _ = _ := by
      rw [sum_by_rank tagRows (fun s => s.card-1) 33
        (fun j => (72-(j+1:ℕ):ℚ)/(j+1:ℕ)) hb]
      unfold harmonic
      apply Finset.sum_congr rfl
      intro i _
      rw [tagRows_rank]
      ring

theorem tag_trace : tagTrace (fun s : ↥tagRows => tagVec s.1) = 2*harmonic := by
  unfold tagTrace
  rw [← tag_harmonic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [dot_tagVec, inter_self]
  have hcard : Fintype.card Tag = 72 := by decide
  rw [hcard]
  have hn : (s.1.card : ℚ) ≠ 0 := by exact_mod_cast (tagRows_card_pos s).card_ne_zero
  field_simp
  ring

#print axioms SpectralH89.Hnum_cast
#print axioms SpectralH89.tag_trace
end SpectralH89
