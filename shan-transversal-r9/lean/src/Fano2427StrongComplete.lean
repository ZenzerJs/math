import F2427Strong0Excluded
import F2427Strong1Excluded
import F2427Strong2Excluded

set_option maxHeartbeats 0
namespace ShanDenseSearch.Fano2427Strong17
open Fano2427Repair Fano2427Design
theorem strong_complete : ∀ R∈highF, Fano12.DomainExcluded R badA := by
  intro R h
  simp only [highF,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact F2427Strong0.excluded
  · exact F2427Strong1.excluded
  · exact F2427Strong2.excluded
#print strong_complete
#print axioms strong_complete
end ShanDenseSearch.Fano2427Strong17
