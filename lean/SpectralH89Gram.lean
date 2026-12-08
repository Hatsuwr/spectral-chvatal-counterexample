import SpectralH89Arithmetic
import SpectralH92Prime
open scoped BigOperators Matrix
open Finset SpectralH92
namespace SpectralH89
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
abbrev OldSpace := Fin 13

def x89 (s : Finset OldSpace) := oldX (K : ℚ) s (z14 s.card : ℚ)
def y89 (s : Finset OldSpace) := oldY (2 * (y14 s.card : ℚ)) (z14 s.card : ℚ)

theorem x89_norm (s : Finset OldSpace) :
    dot (x89 s) (x89 s) = 2 * (xNorm s.card : ℚ) := by
  rw [x89, dot_oldX]
  simp only [xNorm, inter_self, Fintype.card_fin]
  push_cast
  ring

theorem y89_norm (s : Finset OldSpace) :
    dot (y89 s) (y89 s) = (yNorm s.card : ℚ) := by
  rw [y89, dot_oldY]
  simp only [yNorm]
  push_cast
  ring

def ri (s : Finset OldSpace) : Fin 14 :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ)⟩

theorem old_match89 (s t : Finset OldSpace) (h : Disjoint s t) :
    dot (x89 s) (x89 t) = 2 * dot (y89 s) (y89 t) := by
  have hst : s.card + t.card ≤ 13 := by
    rw [← card_union_of_disjoint h]
    simpa using (s∪t).card_le_univ
  have hi := rank_disjoint (ri s) (ri t) hst
  change y14 s.card * y14 t.card = 14 * ((s.card:ℤ)*z14 t.card+(t.card:ℤ)*z14 s.card) at hi
  have hq : (y14 s.card : ℚ) * (y14 t.card : ℚ) =
      14 * ((s.card:ℚ)*(z14 t.card:ℚ)+(t.card:ℚ)*(z14 s.card:ℚ)) := by exact_mod_cast hi
  rw [x89, x89, y89, y89, dot_oldX, dot_oldY, disjoint_iff_inter_eq_empty.mp h]
  simp only [card_empty, Nat.cast_zero, mul_zero, zero_add]
  norm_num [K]
  linear_combination -16384 * hq

theorem y89_nonnegative (s t : Finset OldSpace) : 0 ≤ dot (y89 s) (y89 t) := by
  have h := rank_y_nonnegative (ri s) (ri t)
  change 0 ≤ 16384*y14 s.card*y14 t.card+z14 s.card*z14 t.card at h
  have hq : 0 ≤ 16384*(y14 s.card:ℚ)*(y14 t.card:ℚ)+(z14 s.card:ℚ)*(z14 t.card:ℚ) :=
    by exact_mod_cast h
  rw [y89, y89, dot_oldY]
  nlinarith only [hq]

theorem x89_twice_y89 (s t : Finset OldSpace) : 2*dot (y89 s) (y89 t) ≤ dot (x89 s) (x89 t) := by
  by_cases h : Disjoint s t
  · rw [old_match89 s t h]
  have hc : 1 ≤ (s ∩ t).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (fun he => h (disjoint_iff_inter_eq_empty.mpr he)))
  have hq : (1:ℚ) ≤ ((s∩t).card : ℚ) := by exact_mod_cast hc
  have hi := rank_overlap (ri s) (ri t)
  change 0 ≤ K^2*13+K*((s.card:ℤ)*z14 t.card+(t.card:ℤ)*z14 s.card)
    -16384*y14 s.card*y14 t.card at hi
  have hm : 0 ≤ (K:ℚ)^2*13+(K:ℚ)*((s.card:ℚ)*(z14 t.card:ℚ)+(t.card:ℚ)*(z14 s.card:ℚ))
    -16384*(y14 s.card:ℚ)*(y14 t.card:ℚ) := by exact_mod_cast hi
  have hz : 0 ≤ (K:ℚ)^2*13*(((s∩t).card:ℚ)-1) := mul_nonneg (by positivity) (sub_nonneg.mpr hq)
  rw [x89, x89, y89, y89, dot_oldX, dot_oldY]
  norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  nlinarith only [hm,hz]

theorem tagVec_ge_neg_two {T : Type*} [Fintype T] [DecidableEq T] (s t : Finset T)
    (hs : s.Nonempty) (ht : t.Nonempty) : -2 ≤ dot (tagVec s) (tagVec t) := by
  rw [dot_tagVec]
  have hs' : (0 : ℚ) < (s.card : ℚ) := by exact_mod_cast hs.card_pos
  have ht' : (0 : ℚ) < (t.card : ℚ) := by exact_mod_cast ht.card_pos
  apply (le_div_iff₀ (mul_pos hs' ht')).mpr
  have hh : (0 : ℚ) ≤ (Fintype.card T : ℚ) * ((s∩t).card : ℚ) := by positivity
  linarith only [hh]

theorem witness_nonnegative (s t : Finset OldSpace) (u v : Finset Tag)
    (hu : u.Nonempty) (hv : v.Nonempty) :
    0 ≤ dot (x89 s) (x89 t) + dot (y89 s) (y89 t)*dot (tagVec u) (tagVec v) := by
  have h := mul_le_mul_of_nonneg_left (tagVec_ge_neg_two u v hu hv) (y89_nonnegative s t)
  linarith only [h, x89_twice_y89 s t]

#print axioms SpectralH89.old_match89
#print axioms SpectralH89.witness_nonnegative
end SpectralH89
