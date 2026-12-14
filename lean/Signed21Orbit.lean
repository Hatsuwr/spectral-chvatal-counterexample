import Signed21Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Chain

/-! The 13 least cyclic orbit representatives of weight ten, in increasing
binary-mask order. The argument only needs the sizes and incidences below. -/
namespace Signed21
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def seeds : List ℕ :=
  [1023,1535,1791,1919,1983,2015,2031,2039,2043,2045,2815,2943,3007]
def rot (m k : ℕ) : ℕ := (m * 2^k + m / 2^(13-k)) % 8192
def masks : List ℕ := [
  1023, 1535, 1791, 1919, 1983, 2015, 2031, 2039, 2043, 2045, 2046, 2559, 2815,
  2943, 3007, 3069, 3070, 3327, 3581, 3582, 3711, 3837, 3838, 3903, 3966, 3999,
  4030, 4047, 4055, 4062, 4071, 4075, 4078, 4083, 4085, 4086, 4089, 4090, 4092,
  4607, 4863, 4991, 5055, 5087, 5103, 5111, 5115, 5117, 5118, 5375, 5503, 5567,
  5599, 5630, 5759, 5886, 5951, 6014, 6047, 6095, 6119, 6123, 6131, 6133, 6137,
  6138, 6140, 6399, 6527, 6591, 6623, 6639, 6647, 6651, 6653, 6654, 6783, 6847,
  6879, 6895, 6975, 7071, 7119, 7143, 7155, 7157, 7161, 7162, 7164, 7295, 7359,
  7391, 7407, 7415, 7419, 7421, 7422, 7487, 7519, 7535, 7543, 7583, 7631, 7655,
  7667, 7673, 7674, 7676, 7743, 7775, 7791, 7799, 7803, 7805, 7806, 7839, 7855,
  7863, 7867, 7887, 7911, 7923, 7929, 7932, 7967, 7983, 7991, 7995, 7997, 7998,
  8015, 8023, 8027, 8029, 8039, 8051, 8057, 8060, 8079, 8087, 8091, 8093, 8094,
  8103, 8107, 8109, 8110, 8115, 8121, 8124, 8135, 8139, 8141, 8142, 8147, 8149,
  8150, 8153, 8156, 8163, 8165, 8166, 8169, 8170, 8172, 8177, 8178, 8180, 8184]
def decode (m : ℕ) : Old := univ.filter fun i => m.testBit i.val

def rotations := seeds.flatMap fun m => (List.range 13).map (rot m)

theorem mask_construction (m : ℕ) : m ∈ masks ↔ m ∈ rotations := by
  have one : masks.all (fun a => rotations.contains a) = true := by decide +kernel
  have two : rotations.all (fun a => masks.contains a) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp one m h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp two m h)⟩

private theorem nodup_masks : masks.Nodup := by
  have hc : List.Chain' (· < ·) masks := by decide +kernel
  exact (List.chain'_iff_pairwise.mp hc).imp (fun {_ _} => ne_of_lt)

def maskSet : Finset ℕ := ⟨↑masks, nodup_masks⟩

private theorem decode_inj : Set.InjOn decode ↑maskSet := by
  have hh : masks.all (fun m => decide (m < 8192)) = true := by decide +kernel
  have hb (m : ℕ) (hm : m ∈ maskSet) : m < 2^13 :=
    of_decide_eq_true (List.all_eq_true.mp hh m hm)
  intro a ha b hb' he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have e : (⟨i,hi⟩ : Fin 13) ∈ decode a ↔ (⟨i,hi⟩ : Fin 13) ∈ decode b := by rw [he]
    simp only [decode, mem_filter, mem_univ, true_and] at e
    exact Bool.eq_iff_iff.mpr e
  · have hpow : 2^13 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((hb a ha).trans_le hpow),
        Nat.testBit_lt_two_pow ((hb b hb').trans_le hpow)]

def extra : Finset Old := maskSet.image decode

theorem extra_card : extra.card = 169 := by
  rw [extra, card_image_iff.mpr decode_inj]
  decide +kernel

theorem extra_ten : ∀ a ∈ extra, a.card = 10 := by
  have hh : masks.all (fun m => decide ((decode m).card = 10)) = true := by decide +kernel
  intro a ha
  obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
  exact of_decide_eq_true (List.all_eq_true.mp hh m hm)

theorem extra_regular (p : Fin 13) : (extra.filter (fun a => p ∈ a)).card = 130 := by
  rw [extra, filter_image, card_image_iff.mpr (decode_inj.mono (filter_subset _ _))]
  simp only [decode, mem_filter, mem_univ, true_and]
  fin_cases p <;> decide +kernel

end Signed21
