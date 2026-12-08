import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Rat.Star
import Mathlib.Tactic

/-! Generic rational-vector part of the 92-point spectral counterexample.
The finite-family and concrete arithmetic lemmas are separate. -/
open scoped BigOperators Matrix
open Finset
namespace SpectralH92
variable {I C D X Y Z : Type*}

def dot [Fintype I] (a b : I → ℚ) : ℚ := ∑ k, a k * b k

def gram [Fintype I] (v : C → I → ℚ) : Matrix C C ℚ :=
  fun i j => dot (v i) (v j)

theorem gram_posSemidef [Fintype I] [Fintype C] (v : C → I → ℚ) :
    (gram v).PosSemidef := by
  let V : Matrix C I ℚ := Matrix.of v
  convert Matrix.posSemidef_self_mul_conjTranspose V using 1

theorem pairDifferenceDot [Fintype I] (a b : I → ℚ) :
    (∑ i, ∑ j, (a i - a j) * (b i - b j)) / 2 =
      (Fintype.card I : ℚ) * dot a b - (∑ i, a i) * (∑ j, b j) := by
  classical
  have expand : ∀ i j, (a i - a j) * (b i - b j) =
      a i * b i - a i * b j - a j * b i + a j * b j := by
    intro i j
    ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h₁ : (∑ i, ∑ _j : I, a i * b i) =
      (Fintype.card I : ℚ) * dot a b := by
    simp [dot, ← Finset.mul_sum]
  have h₂ : (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have h₃ : (∑ i, ∑ j, a j * b i) = (∑ i, a i) * (∑ j, b j) := by
    rw [Finset.sum_comm]
    exact h₂
  have h₄ : (∑ _i : I, ∑ j, a j * b j) =
      (Fintype.card I : ℚ) * dot a b := by
    rw [Finset.sum_comm]
    exact h₁
  rw [h₁, h₂, h₃, h₄]
  ring

/-- The product witness, on a sum of coordinate spaces. -/
def prodVec (x : X → ℚ) (y : Y → ℚ) (q : Z → ℚ) : X ⊕ (Y × Z) → ℚ :=
  Sum.elim x (fun k => y k.1 * q k.2)

theorem dot_prodVec [Fintype X] [Fintype Y] [Fintype Z]
    (x x' : X → ℚ) (y y' : Y → ℚ) (q q' : Z → ℚ) :
    dot (prodVec x y q) (prodVec x' y' q') =
      dot x x' + dot y y' * dot q q' := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i, x i * x' i) + (∑ j, ∑ k, (y j * q k) * (y' j * q' k)) = _
  have h : ∀ j k, (y j * q k) * (y' j * q' k) = (y j * y' j) * (q k * q' k) := by
    intro j k
    ring
  simp_rw [h, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

def productWitness (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ) :
    C × D → X ⊕ (Y × Z) → ℚ :=
  fun i => prodVec (x i.1) (y i.1) (q i.2)

theorem product_zero_of_disjoint [Fintype X] [Fintype Y] [Fintype Z]
    (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ) (i j : C × D)
    (hx : dot (x i.1) (x j.1) = dot (y i.1) (y j.1))
    (hq : dot (q i.2) (q j.2) = -1) :
    gram (productWitness x y q) i j = 0 := by
  change dot (prodVec _ _ _) (prodVec _ _ _) = 0
  rw [dot_prodVec, hx, hq, mul_neg_one, add_neg_cancel]

theorem sum_dot_right_of_centered [Fintype D] [Fintype Z]
    (q : D → Z → ℚ) (h : ∀ k, ∑ i, q i k = 0) (z : Z → ℚ) :
    ∑ i, dot z (q i) = 0 := by
  unfold dot
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h, mul_zero]
  simp

section Sums
variable [Fintype C] [Fintype D] [Fintype X] [Fintype Y] [Fintype Z]

def baseTrace (x : C → X → ℚ) : ℚ := ∑ i, dot (x i) (x i)
def baseScore (x : C → X → ℚ) : ℚ := ∑ i, ∑ j, dot (x i) (x j)
def tagTrace (q : D → Z → ℚ) : ℚ := ∑ s, dot (q s) (q s)
def traceQ (M : Matrix (C × D) (C × D) ℚ) : ℚ := ∑ i, M i i
def scoreQ (M : Matrix (C × D) (C × D) ℚ) : ℚ := ∑ i, ∑ j, M i j

theorem product_trace (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ) :
    traceQ (gram (productWitness x y q)) =
      baseTrace x * (Fintype.card D : ℚ) + baseTrace y * tagTrace q := by
  unfold traceQ baseTrace tagTrace
  rw [Fintype.sum_prod_type]
  have h (i : C) (s : D) :
      gram (productWitness x y q) (i,s) (i,s) =
      dot (x i) (x i) + dot (y i) (y i) * dot (q s) (q s) :=
    dot_prodVec _ _ _ _ _ _
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_mul, mul_comm]
  rw [← Finset.mul_sum]

theorem product_score (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ)
    (hc : ∀ k, ∑ s, q s k = 0) :
    scoreQ (gram (productWitness x y q)) =
      baseScore x * (Fintype.card D : ℚ)^2 := by
  unfold scoreQ baseScore
  simp only [Fintype.sum_prod_type]
  have h (i j : C) (s u : D) :
      gram (productWitness x y q) (i,s) (j,u) =
      dot (x i) (x j) + dot (y i) (y j) * dot (q s) (q u) :=
    dot_prodVec _ _ _ _ _ _
  simp_rw [h]
  have hstep (i : C) :
      (∑ s : D, (∑ j : C, (∑ u : D,
        (dot (x i) (x j) + dot (y i) (y j) * dot (q s) (q u))))) =
      (∑ j : C, dot (x i) (x j)) * (Fintype.card D : ℚ)^2 := by
    rw [Finset.sum_comm]
    have hs (j : C) (s : D) :
        (∑ u : D, (dot (x i) (x j) + dot (y i) (y j) * dot (q s) (q u))) =
          (Fintype.card D : ℚ) * dot (x i) (x j) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_dot_right_of_centered q hc]
      simp [nsmul_eq_mul]
    simp_rw [hs]
    simp [nsmul_eq_mul, pow_two, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
    simp_rw [← Finset.mul_sum]
  simp_rw [hstep, Finset.sum_mul]

theorem nonneg_smul_psd {M : Matrix (C × D) (C × D) ℚ}
    (hM : M.PosSemidef) {a : ℚ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  constructor
  · change (a • M)ᴴ = a • M
    rw [Matrix.conjTranspose_smul, star_trivial]
    exact congrArg (fun K => a • K) hM.1
  · intro z
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact mul_nonneg ha (hM.2 z)

theorem normalized_certificate (x : C → X → ℚ) (y : C → Y → ℚ) (q : D → Z → ℚ)
    (disj : C × D → C × D → Prop)
    (hc : ∀ k, ∑ s, q s k = 0)
    (hcancel : ∀ i j, disj i j → dot (x i.1) (x j.1) +
      dot (y i.1) (y j.1) * dot (q i.2) (q j.2) = 0)
    (b : ℚ) (hpos : 0 < baseTrace x * (Fintype.card D : ℚ) + baseTrace y * tagTrace q)
    (hgap : b * (baseTrace x * (Fintype.card D : ℚ) + baseTrace y * tagTrace q)
      < baseScore x * (Fintype.card D : ℚ)^2) :
    ∃ M : Matrix (C × D) (C × D) ℚ, M.PosSemidef ∧ traceQ M = 1 ∧
      (∀ i j, disj i j → M i j = 0) ∧ b < scoreQ M := by
  let G := gram (productWitness x y q)
  have ht : 0 < traceQ G := by simpa only [G, product_trace] using hpos
  refine ⟨(traceQ G)⁻¹ • G, nonneg_smul_psd (gram_posSemidef _) (inv_nonneg.mpr ht.le), ?_, ?_, ?_⟩
  · change (∑ i, (traceQ G)⁻¹ * G i i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · intro i j hij
    change (traceQ G)⁻¹ * G i j = 0
    have hz : G i j = 0 := by
      change dot (prodVec _ _ _) (prodVec _ _ _) = 0
      rw [dot_prodVec]
      exact hcancel i j hij
    rw [hz, mul_zero]
  · change b < ∑ i, ∑ j, (traceQ G)⁻¹ * G i j
    simp_rw [← Finset.mul_sum]
    rw [mul_comm, ← div_eq_mul_inv, lt_div_iff₀ ht]
    change b * traceQ G < scoreQ G
    simpa only [G, product_trace, product_score x y q hc] using hgap

end Sums

#print axioms SpectralH92.normalized_certificate


section ConcreteVectors
variable [Fintype I] [DecidableEq I]

def ind (S : Finset I) (i : I) : ℚ := if i ∈ S then 1 else 0

theorem sum_ind (S : Finset I) : (∑ i, ind S i) = (S.card : ℚ) := by
  unfold ind
  have h : (Finset.univ.filter fun i => i ∈ S) = S := by
    ext i
    simp
  rw [Finset.sum_boole, h]

theorem dot_ind (S T : Finset I) : dot (ind S) (ind T) = ((S ∩ T).card : ℚ) := by
  rw [← sum_ind]
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [ind, hS, hT]

/-- Ordered pairs allow a completely rational construction, at cost of a factor of two. -/
def tagVec (S : Finset I) (ij : I × I) : ℚ :=
  (ind S ij.1 - ind S ij.2) / (S.card : ℚ)

theorem dot_tagVec (S T : Finset I) :
    dot (tagVec S) (tagVec T) =
      2 * ((Fintype.card I : ℚ) * ((S ∩ T).card : ℚ) -
        (S.card : ℚ) * (T.card : ℚ)) / ((S.card : ℚ) * (T.card : ℚ)) := by
  unfold dot tagVec
  rw [Fintype.sum_prod_type]
  simp_rw [div_mul_div_comm, ← Finset.sum_div]
  have h := pairDifferenceDot (ind S) (ind T)
  rw [dot_ind, sum_ind, sum_ind] at h
  congr 1
  linarith

theorem tagVec_disjoint (S T : Finset I) (hs : S.Nonempty) (ht : T.Nonempty)
    (h : Disjoint S T) : dot (tagVec S) (tagVec T) = -2 := by
  rw [dot_tagVec, Finset.disjoint_iff_inter_eq_empty.mp h]
  have hS : (S.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hT : (T.card : ℚ) ≠ 0 := by exact_mod_cast ht.card_ne_zero
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
  field_simp

theorem tagVec_center_of_balanced [Fintype D] (tags : D → Finset I)
    (h : ∀ i j,
      (∑ t, ind (tags t) i / ((tags t).card : ℚ)) =
      ∑ t, ind (tags t) j / ((tags t).card : ℚ))
    (k : I × I) : ∑ t, tagVec (tags t) k = 0 := by
  simp only [tagVec, sub_div, Finset.sum_sub_distrib, h k.1 k.2, sub_self]

def oldX (K : ℚ) (S : Finset I) (z : ℚ) : (I × I) ⊕ Bool → ℚ :=
  Sum.elim (fun ij => K * (ind S ij.1 - ind S ij.2))
    (fun _ => K * (S.card : ℚ) + z)

def oldY (y z : ℚ) : Bool → ℚ := fun b => if b then 64*y else z

theorem dot_oldX (K : ℚ) (S T : Finset I) (z w : ℚ) :
    dot (oldX K S z) (oldX K T w) =
      2 * (K^2 * (Fintype.card I : ℚ) * ((S ∩ T).card : ℚ) +
        K * ((S.card : ℚ) * w + (T.card : ℚ) * z) + z*w) := by
  unfold dot oldX
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ i, ∑ j, (K * (ind S i - ind S j)) * (K * (ind T i - ind T j))) +
    ((K * (S.card : ℚ) + z) * (K * (T.card : ℚ) + w) +
     (K * (S.card : ℚ) + z) * (K * (T.card : ℚ) + w)) = _
  have hh (i j : I) : (K * (ind S i - ind S j)) * (K * (ind T i - ind T j)) =
      K^2 * ((ind S i - ind S j) * (ind T i - ind T j)) := by ring
  simp_rw [hh, ← Finset.mul_sum]
  have eq := pairDifferenceDot (ind S) (ind T)
  rw [dot_ind, sum_ind, sum_ind] at eq
  have eq' : (∑ i, ∑ j, (ind S i - ind S j) * (ind T i - ind T j)) =
      2*((Fintype.card I : ℚ) * ((S ∩ T).card : ℚ) -
        (S.card : ℚ) * (T.card : ℚ)) := by linarith
  rw [eq']
  ring

theorem dot_oldY (y z y' z' : ℚ) :
    dot (oldY y z) (oldY y' z') = 4096*y*y' + z*z' := by
  simp [dot, Fintype.sum_bool, oldY]
  ring

theorem old_match (S T : Finset I) (hST : Disjoint S T) (y z y' z' : ℚ)
    (hy : y*y' = 6*((S.card : ℚ)*z' + (T.card : ℚ)*z)) :
    dot (oldX 24576 S z) (oldX 24576 T z') = 2*dot (oldY y z) (oldY y' z') := by
  rw [dot_oldX, dot_oldY, Finset.disjoint_iff_inter_eq_empty.mp hST]
  rw [show (4096:ℚ)*y*y' = 4096*(y*y') by ring, hy]
  simp <;> ring

end ConcreteVectors

end SpectralH92
