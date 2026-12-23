import F2427FU2A0Excluded
import F2427FU2A1Excluded
import F2427FU2A3Excluded
import F2427FU2A4Excluded
import F2427FU2A5Excluded
import F2427FU2A6Excluded
import F2427FU2A7Excluded
import Fano2427PilotEndpoint
import F2427FU2A9Excluded
import F2427FU2A10Excluded

set_option maxHeartbeats 0
namespace ShanDenseSearch.Fano2427Weak2
open Fano2427Repair Fano2427Design
theorem group2_all_AU_except_bad : ∀ S ∈ AU, S ≠ badA → Fano12.DomainExcluded badF S := by
  intro S hs ne
  simp only [AU, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact F2427FU2A0.excluded
  · exact F2427FU2A1.excluded
  · exact (ne rfl).elim
  · exact F2427FU2A3.excluded
  · exact F2427FU2A4.excluded
  · exact F2427FU2A5.excluded
  · exact F2427FU2A6.excluded
  · exact F2427FU2A7.excluded
  · exact Fano2427Census.pilot_R2A8
  · exact F2427FU2A9.excluded
  · exact F2427FU2A10.excluded
#print group2_all_AU_except_bad
#print axioms group2_all_AU_except_bad
end ShanDenseSearch.Fano2427Weak2
