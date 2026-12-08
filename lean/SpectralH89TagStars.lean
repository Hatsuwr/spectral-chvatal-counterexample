import SpectralH89Balance
open scoped BigOperators
open Finset SpectralH92Families SpectralH92
namespace SpectralH89
set_option maxRecDepth 1500
set_option maxHeartbeats 800000
attribute [local irreducible] tags
theorem tag_stars_eq (i j : Tag) : (star tags i).card = (star tags j).card := by
  have h := tag_weight_balanced (fun _ => 1) i j
  simp only [mul_one, ind, Finset.sum_boole] at h
  exact_mod_cast h

theorem sum_stars {T : Type*} [Fintype T] [DecidableEq T]
    (D : Finset (Finset T)) : (∑ x : T, (SpectralH92Families.star D x).card) = ∑ S ∈ D, S.card := by
  have h (x : T) :
      (SpectralH92Families.star D x).card = ∑ S ∈ D, if x ∈ S then (1 : ℕ) else 0 := by
    simp [SpectralH92Families.star, Finset.sum_boole]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_boole]
  have h' : ((univ : Finset T).filter (fun x => x ∈ S)) = S := by ext; simp
  simp only [h', Nat.cast_id]

theorem tag_stars_exact (x : Tag) : (star tags x).card = 404983622596082444882 := by
  have hrank : ∀ S ∈ tags, S.card < 34 := by
    intro S hS
    have h := (mem_tags S).mp hS
    omega
  have hs := sum_stars tags
  rw [Finset.sum_congr rfl (fun y _ => tag_stars_eq y x)] at hs
  have hh := SpectralH92.sum_by_rank (R := ℕ) tags Finset.card 34 (fun j : ℕ => j) hrank
  simp_rw [tag_rank_exact] at hh
  have hcard : Fintype.card Tag = 72 := by decide
  simp only [Finset.sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_id] at hs
  have ht : (∑ j ∈ range 34,
      (if j ≤ 32 then (72 : ℕ).choose j else if j = 33 then topCount else 0) * j) =
      72 * 404983622596082444882 := by decide +kernel
  simp only [Nat.cast_id] at hh
  have hx : (72 : ℕ) * (star tags x).card = 72 * 404983622596082444882 := hs.trans (hh.trans ht)
  omega

#print axioms SpectralH89.tag_stars_exact

end SpectralH89
