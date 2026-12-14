import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order

/-! The signed example in §3.1. Face coordinates and vector coordinates
are distinct. The last four vector coordinates add no ground points. -/
namespace Signed21
open Finset

abbrev Old := Finset (Fin 13)
abbrev Face := Finset (Fin 13) × Finset (Fin 4) × Finset (Fin 4)
abbrev Coord := Fin 13 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4

def family (X : Finset Old) : Finset Face :=
  Finset.univ.filter (fun f => f.2.2.card < 4 ∧ (f.2.2.card = 0 ∨
    (f.1.card ≤ 6 ∧ f.2.1.card ≤ 2) ∨ (f.2.1.card = 0 ∧ (f.1.card ≤ 9 ∨ f.1 ∈ X))))

def mult (i u j : ℕ) : ℕ :=
  (if j = 0 ∨ (i ≤ 6 ∧ u ≤ 2) ∨ (u = 0 ∧ i ≤ 9) then Nat.choose 13 i
   else if u = 0 ∧ i = 10 then 169 else 0) * Nat.choose 4 u * Nat.choose 4 j

def dot {C : Type} [Fintype C] (w x y : C → ℚ) : ℚ := ∑ c, w c * (x c * y c)

def block (a b c d : ℚ) : Coord → ℚ :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (Sum.elim (fun _ => c) (fun _ => d)))
def w := block (90/13) (11/4) (81/400) (19/400)
def h := block (23/2000) (-7/2200) (-994/405) (494/95)

def tagCount (j : ℕ) := if j ≤ 1 then 0 else if j = 2 then 2 else 4
def moment (i u j : ℕ) (a b c d : ℚ) : ℚ :=
  (i:ℚ)*a + (u:ℚ)*b + (j:ℚ)*c + (tagCount j:ℚ)*d
def mass (i u j : ℕ) := moment i u j (90/13) (11/4) (81/400) (19/400)
def linear (i u j : ℕ) :=
  moment i u j ((90/13)*(23/2000)) ((11/4)*(-7/2200))
    ((81/400)*(-994/405)) ((19/400)*(494/95))
def energy (i u j : ℕ) :=
  moment i u j ((90/13)*(23/2000)^2) ((11/4)*(-7/2200)^2)
    ((81/400)*(-994/405)^2) ((19/400)*(494/95)^2)
def score (i u j : ℕ) :=
  if i ≤ 6 then energy i u j - (linear i u j)^2 / mass i u j
  else energy i u j + (linear i u j)^2 / (102 - mass i u j)

end Signed21
