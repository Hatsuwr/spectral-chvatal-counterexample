import Signed21Orbit
import Signed21Counting
import Signed21Arithmetic
import Signed21Geometry
import Signed21Faces
import Signed21Gram
import Signed21Hoffman
import Signed21Eigen

/-! Two independent statements of the signed 21-point result.
The theta certificate uses exactly the nonempty faces. The weighted Hoffman
bound uses all faces, with a loop at the empty face. -/
namespace Signed21
open Finset

attribute [local irreducible] family extra rows groundFamily
set_option maxRecDepth 700
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 300000

abbrev Actual := ↥(rows extra)
abbrev AllFaces := ↥(groundFamily extra)

theorem ground_size : Fintype.card Ground = 21 := by simp [Ground]

theorem face_count : (groundFamily extra).card = 816274 := by
  rw [groundFamily, card_image_of_injective _ join_inj]
  exact family_card extra extra_ten extra_card

theorem hereditary (a b : Finset Ground) (ha : a ∈ groundFamily extra) (hb : b ⊆ a) :
    b ∈ groundFamily extra := down_closed extra extra_ten a b ha hb

theorem all_stars (p : Ground) :
    ((rows extra).filter (fun a => p ∈ a)).card =
      Sum.elim (fun _ => 342554) (Sum.elim (fun _ => 294912) (fun _ => 342601)) p := by
  rw [star_card]
  rcases p with p | (p | p)
  · simpa only [joinFace, inl_mem_disjSum, Sum.elim_inl] using
      star_old extra extra_ten extra_regular p
  · simpa only [joinFace, inl_mem_disjSum, inr_mem_disjSum, Sum.elim_inl, Sum.elim_inr] using
      star_aux extra extra_ten extra_card p
  · simpa only [joinFace, inr_mem_disjSum, Sum.elim_inr] using
      star_special extra extra_ten extra_card p

theorem largest :
    (∀ p : Ground, ((rows extra).filter (fun a => p ∈ a)).card ≤ 342601) ∧
    (∃ p : Ground, ((rows extra).filter (fun a => p ∈ a)).card = 342601) := by
  constructor
  · intro p
    rw [all_stars]
    rcases p with p | (p | p) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> decide
  · exact ⟨Sum.inr (Sum.inr 0), all_stars _⟩

def actualRow (i : Actual) : Coord → ℚ := row (splitFace i.val)

theorem actual_gap : threshold * dot w h h <
    ∑ i : Actual, dot w (actualRow i) (actualRow i) := by
  have hempty : score (splitFace ∅).1.card (splitFace ∅).2.1.card
      (splitFace ∅).2.2.card = 0 := by decide +kernel
  simp only [actualRow, row_sq]
  rw [sum_rows extra (fun f => score f.1.card f.2.1.card f.2.2.card) hempty,
    grouped extra extra_ten extra_card score, norm_h]
  exact signed_gap

theorem actual_matrix :
    ∃ M : Matrix Actual Actual ℚ,
      (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → realMatrix M i j = 0) ∧
      (342601 : ℝ) + 27/100 < ∑ i, ∑ j, realMatrix M i j := by
  have hh : 0 < dot w h h := by rw [norm_h]; norm_num
  have M := certificate_real w h actualRow (fun i j => Disjoint i.1 j.1) threshold
    (by decide +kernel) w_pos hh (fun i => row_h _)
    (fun i j hd => row_disjoint _ _ (disjoint_split hd)) actual_gap
  norm_num [threshold] at M ⊢
  exact M

/-- A concrete rational Lovász theta witness, with PSD and all inequalities over ℝ. -/
theorem spectral_chvatal_counterexample_21_real :
    Fintype.card Ground = 21 ∧ (groundFamily extra).card = 816274 ∧
    (∀ a b : Finset Ground, a ∈ groundFamily extra → b ⊆ a → b ∈ groundFamily extra) ∧
    ∅ ∉ rows extra ∧
    (∀ p : Ground, ((rows extra).filter (fun a => p ∈ a)).card ≤ 342601) ∧
    (∃ p : Ground, ((rows extra).filter (fun a => p ∈ a)).card = 342601) ∧
    ∃ M : Matrix Actual Actual ℚ,
      (realMatrix M).PosSemidef ∧ (∑ i, realMatrix M i i) = 1 ∧
      (∀ i j, Disjoint i.1 j.1 → realMatrix M i j = 0) ∧
      (342601 : ℝ) + 27/100 < ∑ i, ∑ j, realMatrix M i j :=
  ⟨ground_size, face_count, hereditary, (by rw [rows]; exact not_mem_erase _ _), largest.1, largest.2, actual_matrix⟩

private def embedSubset {α : Type} {A B : Finset α} (hab : A ⊆ B) : ↥A ↪ ↥B where
  toFun i := ⟨i.val, hab i.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun z : ↥B => z.val) he)

private theorem rows_subset : rows extra ⊆ groundFamily extra := by
  rw [rows]
  exact erase_subset _ _

private theorem via_nonempty {α : Type} [DecidableEq α]
    (A B : Finset (Finset α)) [Nonempty ↥B] (hab : A ⊆ B)
    (ha : ∅ ∉ A) (hne : A.Nonempty)
    (W : Matrix ↥A ↥A ℝ) (t : ℝ)
    (hp : W.PosSemidef) (htr : (∑ i, W i i) = 1)
    (hz : ∀ i j, Disjoint i.1 j.1 → W i j = 0) (hgap : t < ∑ i, ∑ j, W i j)
    (H : Matrix ↥B ↥B ℝ) (hs : H.IsHermitian)
    (hd : ∀ i j, ¬ Disjoint i.1 j.1 → H i j = 0)
    (h1 : ∀ i, ∑ j, H i j = 1) :
    t < (Fintype.card ↥B : ℝ) * (-leastEigenvalue hs) / (1 + -leastEigenvalue hs) := by
  let e := embedSubset (A := A) (B := B) hab
  have hdg : ∃ i, H i i = 0 := by
    obtain ⟨a, hmem⟩ := hne
    refine ⟨e ⟨a,hmem⟩, hd _ _ ?_⟩
    change ¬ Disjoint a a
    intro he
    have hem : a = ∅ := disjoint_self.mp he
    exact ha (hem ▸ hmem)
  obtain ⟨h0, hpsd⟩ := hoffman_shift hs hdg
  exact hoffman e (fun i j => Disjoint i.1 j.1) W t hp htr hz hgap
    H _ h0 (fun i j => hd (e i) (e j)) h1 hpsd

private theorem has_row : (rows extra).Nonempty := by
  obtain ⟨p,hp⟩ := largest.2
  have hpos := card_pos.mp (show 0 < ((rows extra).filter (fun a => p ∈ a)).card by
    rw [hp]; decide)
  exact hpos.mono (filter_subset _ _)

instance : Nonempty AllFaces := by
  have hcard : Fintype.card AllFaces = 816274 := by
    rw [Fintype.card_coe, face_count]
  exact Fintype.card_pos_iff.mp (by rw [hcard]; decide)

/-- Conjecture H in the looped-empty convention. This is uniform over every
real symmetric matrix supported on disjoint pairs and having row sums one. -/
theorem weighted_hoffman_gap_21 (H : Matrix AllFaces AllFaces ℝ) (hs : H.IsHermitian)
    (hd : ∀ i j, ¬ Disjoint i.1 j.1 → H i j = 0)
    (h1 : ∀ i, ∑ j, H i j = 1) :
    (342601 : ℝ) + 27/100 <
      (Fintype.card AllFaces : ℝ) * (-leastEigenvalue hs) / (1 + -leastEigenvalue hs) := by
  obtain ⟨M, hp, htr, hz, hgap⟩ := actual_matrix
  exact via_nonempty (rows extra) (groundFamily extra) rows_subset
    (spectral_chvatal_counterexample_21_real.2.2.2.1) has_row (realMatrix M) _
    hp htr hz hgap H hs hd h1

#print axioms spectral_chvatal_counterexample_21_real
#print axioms weighted_hoffman_gap_21
end Signed21
