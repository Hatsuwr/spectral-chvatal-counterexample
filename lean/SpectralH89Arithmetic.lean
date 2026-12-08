import SpectralH89Tag

open scoped BigOperators
open Finset
namespace SpectralH89
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def mult (j : ℕ) : ℤ := if j ≤ 5 then 13 else 3
def baseRows (j : ℕ) : ℤ := (Nat.choose 13 j : ℤ) * mult j
def y14 (j : ℕ) : ℤ := if j ≤ 6 then 14*j else if j < 13 then 10*(13-(j:ℤ)) else 0
def z14 (j : ℕ) : ℤ := if j = 13 then 0 else y14 j-7*j
def K : ℤ := 14*16384
def xNorm (j : ℕ) : ℤ := K^2*13*j+2*K*j*z14 j+z14 j^2
def yNorm (j : ℕ) : ℤ := 16384*y14 j^2+z14 j^2
def xLast (j : ℕ) : ℤ := K*j+z14 j
def total (f : ℕ → ℤ) : ℤ := ∑ j ∈ range 14, baseRows j*f j
def A : ℤ := total xNorm
def B : ℤ := total yNorm
def J : ℤ := (total xLast)^2
def Ntag (j : ℕ) : ℕ := if j ≤ 32 then (72 : ℕ).choose j else if j = 33 then topCount else 0
def M : ℤ := 968543419931695548294
def P : ℤ := M-1
def largest : ℤ := 20228 * M
def H : ℕ := (List.range 33).foldl (fun u i => Nat.lcm u (i+1)) 1
def Hnum : ℤ := ∑ i ∈ range 33, (Ntag (i+1) : ℤ)*(72-(i+1:ℕ) : ℤ)*(H/(i+1):ℕ)
def traceNum : ℤ := A*P*H+B*Hnum
def scoreNum : ℤ := J*P^2*H

theorem integer_certificate : 0 < traceNum ∧ largest * traceNum < scoreNum := by
  decide +kernel

theorem rank_disjoint : ∀ s t : Fin 14, s.val + t.val ≤ 13 →
    y14 s.val * y14 t.val = 14 * ((s.val : ℤ)*z14 t.val+(t.val : ℤ)*z14 s.val) := by
  decide +kernel

theorem rank_y_nonnegative : ∀ s t : Fin 14,
    0 ≤ 16384*y14 s.val*y14 t.val+z14 s.val*z14 t.val := by
  decide +kernel

theorem rank_overlap : ∀ s t : Fin 14,
    0 ≤ K^2*13+K*((s.val : ℤ)*z14 t.val+(t.val : ℤ)*z14 s.val)
      -16384*y14 s.val*y14 t.val := by
  decide +kernel

theorem rank_data : (∑ j ∈ range 14, baseRows j) = 48376 ∧
    (∑ j ∈ range 13, (Nat.choose 12 j : ℤ)*mult (j+1)) = 20228 ∧
    ∑ i ∈ range 34, (Ntag i : ℤ)*(i : ℤ) = 72*404983622596082444882 := by
  decide +kernel

#print axioms SpectralH89.integer_certificate
#print axioms SpectralH89.rank_disjoint
#print axioms SpectralH89.rank_overlap
#print axioms SpectralH89.rank_data
end SpectralH89
