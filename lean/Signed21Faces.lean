import Signed21Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators

/-! Reassemble the three physical blocks as subsets of a single 21-point
ground set. All graph vertices are actual nonempty members of the family. -/
namespace Signed21
open Finset
attribute [local irreducible] family

abbrev Ground := Fin 13 ⊕ Fin 4 ⊕ Fin 4

def joinFace (f : Face) : Finset Ground := f.1.disjSum (f.2.1.disjSum f.2.2)
def splitFace (z : Finset Ground) : Face := (z.toLeft, z.toRight.toLeft, z.toRight.toRight)

@[simp] theorem split_join (f : Face) : splitFace (joinFace f) = f := by
  simp [splitFace, joinFace]

@[simp] theorem join_split (z : Finset Ground) : joinFace (splitFace z) = z := by
  simp [splitFace, joinFace, toLeft_disjSum_toRight]

theorem join_inj : Function.Injective joinFace := Function.LeftInverse.injective split_join

def groundFamily (X : Finset Old) : Finset (Finset Ground) := (family X).image joinFace
def rows (X : Finset Old) : Finset (Finset Ground) := (groundFamily X).erase ∅

theorem mem_ground {X : Finset Old} {z : Finset Ground} :
    z ∈ groundFamily X ↔ splitFace z ∈ family X := by
  constructor
  · intro hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    simpa only [split_join] using hf
  · exact fun hz => mem_image.mpr ⟨_, hz, join_split z⟩

theorem down_closed (X : Finset Old) (ht : ∀ s ∈ X, s.card = 10)
    (a b : Finset Ground) (ha : a ∈ groundFamily X) (hb : b ⊆ a) : b ∈ groundFamily X := by
  have ho := toLeft_subset_toLeft hb
  have hi := card_le_card ho
  have hu := card_le_card (toLeft_subset_toLeft (toRight_subset_toRight hb))
  have hj := card_le_card (toRight_subset_toRight (toRight_subset_toRight hb))
  simp only [mem_ground, family, mem_filter, mem_univ, true_and, splitFace] at ha ⊢
  refine ⟨by omega, ?_⟩
  rcases ha.2 with h | h | ⟨h, h' | h'⟩
  · left; omega
  · right; left; omega
  · right; right; exact ⟨by omega, Or.inl (by omega)⟩
  · right; right
    refine ⟨by omega, ?_⟩
    by_cases he : b.toLeft = a.toLeft
    · exact Or.inr (he.symm ▸ h')
    · have := ht _ h'
      have := card_lt_card (show b.toLeft ⊂ a.toLeft from ⟨ho, fun z => he (Subset.antisymm ho z)⟩)
      left; omega

theorem disjoint_split {a b : Finset Ground} (hd : Disjoint a b) :
    Disjoint (splitFace a) (splitFace b) := by
  simp only [splitFace, Prod.disjoint_iff, Finset.disjoint_left, mem_toLeft, mem_toRight]
  exact ⟨fun _ ha hb => Finset.disjoint_left.mp hd ha hb,
    fun _ ha hb => Finset.disjoint_left.mp hd ha hb,
    fun _ ha hb => Finset.disjoint_left.mp hd ha hb⟩

theorem star_card (X : Finset Old) (p : Ground) :
    ((rows X).filter (fun a => p ∈ a)).card =
      ((family X).filter (fun f => p ∈ joinFace f)).card := by
  have h : ((rows X).filter (fun a => p ∈ a)) = (groundFamily X).filter (fun a => p ∈ a) := by
    ext a
    simp only [rows, mem_filter, mem_erase]
    exact ⟨fun hb => ⟨hb.1.2,hb.2⟩, fun hb => ⟨⟨ne_empty_of_mem hb.2,hb.1⟩,hb.2⟩⟩
  rw [h, groundFamily, filter_image, card_image_of_injective _ join_inj]

theorem sum_rows (X : Finset Old) (g : Face → ℚ) (hzero : g (splitFace ∅) = 0) :
    ∑ a : ↥(rows X), g (splitFace a.1) = ∑ f ∈ family X, g f := by
  change (∑ a ∈ (rows X).attach, g (splitFace a.1)) = _
  rw [sum_attach (rows X) (fun a => g (splitFace a)), rows]
  trans ∑ a ∈ groundFamily X, g (splitFace a)
  · apply sum_subset (erase_subset _ _)
    intro a ha hn
    have : a = ∅ := by
      by_contra hne
      exact hn (mem_erase.mpr ⟨hne,ha⟩)
    exact this.symm ▸ hzero
  rw [groundFamily, sum_image join_inj.injOn]
  simp only [split_join]

end Signed21
