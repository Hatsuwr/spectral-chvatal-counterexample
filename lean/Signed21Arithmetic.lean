import Signed21Defs

/-! Exact rational Rayleigh-quotient comparison for the signed example.
The threshold is the largest star plus 27/100. -/
namespace Signed21
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def threshold : ℚ := 342601 + 27/100

theorem signed_gap :
    threshold * (3574265741/356400000) <
      ∑ i ∈ range 14, ∑ u ∈ range 5, ∑ j ∈ range 4, (mult i u j : ℚ) * score i u j := by
  decide +kernel

end Signed21
