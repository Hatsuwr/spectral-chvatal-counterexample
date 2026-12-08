import SpectralH92Families

open scoped BigOperators
set_option maxHeartbeats 50000
set_option maxRecDepth 1500

namespace SpectralH92
open SpectralH92Families

abbrev BaseIndex := ↥baseFamily
abbrev TagIndex := ↥(tagFamily.erase ∅)
abbrev GroundIndex := ↥nonemptyRows
abbrev ActiveIndex := BaseIndex × TagIndex

def joinNonemptyEmbedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (Finset α)) (T : Finset (Finset β)) :
    (↥S × ↥(T.erase ∅)) ↪ ↥((joinFamilies S T).erase ∅) where
  toFun r := ⟨r.1.val.disjSum r.2.val, by
    have htag := Finset.mem_erase.mp r.2.property
    have hz : r.1.val.disjSum r.2.val ≠ (∅ : Finset (α ⊕ β)) := by
      intro he
      have hv := congrArg (fun F : Finset (α ⊕ β) => F.toRight) he
      simp only [Finset.toRight_disjSum] at hv
      exact htag.1 hv
    exact Finset.mem_erase.mpr ⟨hz, (mem_joinFamilies (S := S) (T := T)).mpr
      (by simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum] using
        And.intro r.1.property htag.2)⟩⟩
  inj' := by
    intro a b h
    have hp := Finset.disjSum_inj.mp (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)

def activeToGround : ActiveIndex ↪ GroundIndex :=
  joinNonemptyEmbedding baseFamily tagFamily

@[simp] theorem activeToGround_val (a : ActiveIndex) :
    (activeToGround a).val = a.1.val.disjSum a.2.val := rfl

theorem active_disjoint_projections (a b : ActiveIndex)
    (h : Disjoint (activeToGround a).val (activeToGround b).val) :
    Disjoint a.1.val b.1.val ∧ Disjoint a.2.val b.2.val := by
  constructor
  · rw [Finset.disjoint_left]
    intro x ha hb
    exact (Finset.disjoint_left.mp h)
      (a := Sum.inl x) (by simpa only [activeToGround_val, Finset.inl_mem_disjSum] using ha) (by simpa only [activeToGround_val, Finset.inl_mem_disjSum] using hb)
  · rw [Finset.disjoint_left]
    intro x ha hb
    exact (Finset.disjoint_left.mp h)
      (a := Sum.inr x) (by simpa only [activeToGround_val, Finset.inr_mem_disjSum] using ha) (by simpa only [activeToGround_val, Finset.inr_mem_disjSum] using hb)

theorem active_disjoint_old (a b : ActiveIndex)
    (h : Disjoint (activeToGround a).val (activeToGround b).val) :
    Disjoint a.1.val.toLeft b.1.val.toLeft := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact (Finset.disjoint_left.mp (active_disjoint_projections a b h).1)
    (a := Sum.inl x) (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)

noncomputable def extendByZero {α β V : Type*} [Zero V]
    (e : α ↪ β) (v : α → V) (b : β) : V := by
  classical
  exact if h : ∃ a, e a = b then v (Classical.choose h) else 0

theorem extendByZero_apply {α β V : Type*} [Zero V] (e : α ↪ β)
    (v : α → V) (a : α) : extendByZero e v (e a) = v a := by
  classical
  let h : ∃ b, e b = e a := ⟨a, rfl⟩
  unfold extendByZero
  rw [dif_pos h, e.injective (Classical.choose_spec h)]

theorem extendByZero_notin {α β V : Type*} [Zero V] (e : α ↪ β)
    (v : α → V) (b : β) (h : ¬∃ a, e a = b) : extendByZero e v b = 0 := by
  classical
  simp [extendByZero, h]

theorem sum_extendByZero {α β V M : Type*} [Fintype α] [Fintype β]
    [Zero V] [AddCommMonoid M] (e : α ↪ β) (v : α → V)
    (f : V → M) (hf : f 0 = 0) :
    (∑ b : β, f (extendByZero e v b)) = ∑ a : α, f (v a) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.image e, f (extendByZero e v b) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ h
      have h' : ¬∃ a, e a = b := by simpa using h
      rw [extendByZero_notin e v b h', hf]
    _ = _ := by
      rw [Finset.sum_image (fun x _ y _ h => e.injective h)]
      simp only [extendByZero_apply]

end SpectralH92

#print axioms SpectralH92.active_disjoint_old
#print axioms SpectralH92.sum_extendByZero
