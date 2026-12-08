import Std

/-!
Exact arithmetic for the 92-point plain-cutoff spectral-H example.
This is the arithmetic layer: it checks the star and objective inequalities.
It does not yet identify these sums with the trace and objective of the
semidefinite witness (that requires separate combinatorial/Gram lemmas).
-/

namespace SpectralH92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def choose (n k : Nat) : Nat :=
  if k > n then 0
  else (List.range k).foldl (fun c j => c * (n - j) / (j + 1)) 1

def sumTo (k : Nat) (f : Nat → Int) : Int :=
  (List.range (k + 1)).foldl (fun a i => a + f i) 0

def mult (j : Nat) : Int := if j ≤ 4 then 5 else 1

def baseRows (j : Nat) : Int := choose 11 j * mult j

def baseSize : Int := sumTo 11 baseRows

def baseStar : Int := sumTo 10 (fun i => choose 10 i * mult (i + 1))

def helpers : Int := sumTo 4 (fun i => choose 11 i)

def y6 (j : Nat) : Int := if j ≤ 5 then 6 * (j : Int) else 4 * (11 - (j : Int))

def z6 (j : Nat) : Int := if j = 11 then 0 else y6 j - 3 * (j : Int)

def Z : Int := sumTo 11 (fun j => baseRows j * z6 j)
def IZ : Int := sumTo 11 (fun j => baseRows j * j * z6 j)
def ZZ : Int := sumTo 11 (fun j => baseRows j * z6 j ^ 2)
def YY : Int := sumTo 11 (fun j => baseRows j * y6 j ^ 2)

def scale : Int := 4096
def den : Int := 36 * scale
def A : Int := 121 * baseStar * scale * den + 12 * scale * IZ + ZZ
def B : Int := scale * YY + ZZ
def J : Int := 121 * baseStar ^ 2 * scale * den + 132 * scale * baseStar * Z + Z ^ 2

def tagCount (j : Nat) : Int := choose 78 j
def tagSize : Int := sumTo 33 tagCount
def tagNonempty : Int := tagSize - 1
def tagTotalRank : Int := sumTo 33 (fun j => j * tagCount j)
def tagStar : Int := sumTo 32 (fun j => choose 77 j)

def harmonicDen : Nat := (List.range 33).foldl (fun d i => Nat.lcm d (i + 1)) 1

def harmonicNum : Int :=
  sumTo 32 (fun i =>
    let j := i + 1
    tagCount j * (78 - (j : Int)) * (harmonicDen / j : Nat))

def traceNum : Int := A * tagNonempty * harmonicDen + B * harmonicNum
def objectiveNum : Int := J * tagNonempty ^ 2 * harmonicDen
def gapNum : Int := objectiveNum - baseStar * tagSize * traceNum

theorem base_counts :
    baseSize = 4296 ∧ baseStar = 1728 ∧
    2 * helpers = 1124 ∧ helpers = 562 ∧
    2 * helpers ≤ baseStar := by decide +kernel

theorem matched_pair_totals :
    den = 147456 ∧ A = 126290108388015 ∧
    B = 8077038255 ∧ J = 218250183064396681 := by decide +kernel

theorem tag_count_bounds :
    0 < tagNonempty ∧
    78 * tagStar = tagTotalRank ∧
    baseSize * tagStar ≤ baseStar * tagSize := by decide +kernel

theorem harmonic_clear :
    ∀ i : Fin 33, (i.val + 1) ∣ harmonicDen := by decide +kernel

theorem strict_gram_certificate :
    0 < traceNum ∧ 0 < gapNum ∧
    9785412 * (tagSize * traceNum) < 10 ^ 12 * gapNum := by decide +kernel

-- Equality of the matched kernels for disjoint old masks is checked over
-- ranks; the actual intersection contribution is zero on a disjoint pair.
theorem disjoint_rank_identity :
    ∀ a b : Fin 12, 0 < a.val → 0 < b.val → a.val + b.val ≤ 11 →
      (a.val : Int) * z6 b.val * 6 + (b.val : Int) * z6 a.val * 6 =
      y6 a.val * y6 b.val := by decide +kernel

/-- Exact data describing the concrete instance, independent of decimal formatting. -/
def groundSize : Nat := 11 + 3 + 78
def maximalBaseCount : Nat := 1 + 2 * choose 11 4
def maximalProductCount : Nat := maximalBaseCount * choose 78 33
def largestProductStar : Int := baseStar * tagSize

theorem stated_example_counts :
    groundSize = 92 ∧
    maximalBaseCount = 661 ∧
    maximalProductCount = 7206336798387426000353780 ∧
    tagSize = 32139719038260738763842 ∧
    largestProductStar = 55537434498114556583918976 := by decide +kernel

theorem witness_score_bounds :
    largestProductStar * traceNum < objectiveNum ∧
    55537434812614972340553372 * traceNum < objectiveNum ∧
    objectiveNum < 55537434812614972340553373 * traceNum := by decide +kernel

/-- Squares of the two rational-vector components after integer rescaling. -/
def KN : Int := 6 * scale
def xNormSqAtRank (i : Nat) : Int :=
  11 * KN ^ 2 * (i : Int) + 2 * KN * (i : Int) * z6 i + z6 i ^ 2
def yNormSqAtRank (i : Nat) : Int := scale * y6 i ^ 2 + z6 i ^ 2
def xLastAtRank (i : Nat) : Int := KN * (i : Int) + z6 i

theorem explicit_vector_rank_total_evals :
    sumTo 11 (fun i => baseRows i * xNormSqAtRank i) = A ∧
    sumTo 11 (fun i => baseRows i * yNormSqAtRank i) = B ∧
    (sumTo 11 (fun i => baseRows i * xLastAtRank i)) ^ 2 = J := by decide +kernel

theorem harmonic_den_positive : 0 < harmonicDen := by decide +kernel

end SpectralH92

#print axioms SpectralH92.base_counts
#print axioms SpectralH92.strict_gram_certificate
#print axioms SpectralH92.disjoint_rank_identity

#print axioms SpectralH92.witness_score_bounds
