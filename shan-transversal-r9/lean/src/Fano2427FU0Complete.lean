import Fano2427CheckedTwo
import F2427FU0A0Excluded
import F2427FU0A1Excluded
import F2427FU0A2Excluded
import F2427FU0A3Excluded
import F2427FU0A4Excluded
import F2427FU0A5Excluded
import F2427FU0A6Excluded
import F2427FU0A7Excluded
import F2427FU0A9Excluded
import F2427FU0A10Excluded

namespace ShanDenseSearch.Fano2427Weak0
open Fano2427Design Fano2427Census Fano12
set_option maxHeartbeats 0
theorem all_AU : ∀ S ∈ AU, DomainExcluded capF S := by
  intro S hs
  simp only [AU, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact F2427FU0A0.excluded
  · exact F2427FU0A1.excluded
  · exact F2427FU0A2.excluded
  · exact F2427FU0A3.excluded
  · exact F2427FU0A4.excluded
  · exact F2427FU0A5.excluded
  · exact F2427FU0A6.excluded
  · exact F2427FU0A7.excluded
  · exact cap_R0A8
  · exact F2427FU0A9.excluded
  · exact F2427FU0A10.excluded
#print all_AU
#print axioms all_AU
end ShanDenseSearch.Fano2427Weak0
