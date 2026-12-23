import HistoricalPhysicalU3Core
import F2427FU0A2Excluded
import F2427FU1A4Join
import F2427FU2A4Excluded
import F2427FU0A4Excluded
import F2427FU1A2Join
import F2427Strong1Excluded
import F2427Strong0Excluded
import F2427Strong2Excluded
namespace ShanDenseSearch.Historical2537
open ShanDenseSemantics Fano13 Fano12 Fano2426Compact SharedPhysical22
set_option maxHeartbeats 0
set_option maxRecDepth 16000
def targets : List AxisPair := [([1536,2304,2560,4608,6144,8448],[9,10,12,17,18,20,33,66,72,80]),([1536,2304,2560,4608,8448,10240],[9,10,12,17,18,33,36,65,66,72]),([1536,2560,4608,6144,8704,10240],[9,10,12,17,18,33,36,65,66,72]),([1536,2304,2560,4608,6144,8448],[9,10,12,17,18,33,36,65,66,72]),([1536,2304,2560,4608,8448,10240],[9,10,12,17,18,20,33,66,72,80]),([1536,2560,4608,6144,8448,8704,10240],[9,10,12,17,18,20,33,66,72,80]),([1536,2304,2560,4608,6144,8704,10240],[9,10,12,17,18,20,33,66,72,80]),([1536,2560,4608,6144,8704,9216,10240],[9,10,12,17,18,20,33,66,72,80])]
theorem all_closed : ∀ z ∈ targets, DomainExcluded z.1 z.2 := by
  intro z hz
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @Fano2427Weak0.F2427FU0A2.excluded
  · exact @Fano2427FU1.A4.excluded
  · exact @Fano2427Weak2.F2427FU2A4.excluded
  · exact @Fano2427Weak0.F2427FU0A4.excluded
  · exact @Fano2427FU1.A2.excluded
  · exact @Fano2427Strong17.F2427Strong1.excluded
  · exact @Fano2427Strong17.F2427Strong0.excluded
  · exact @Fano2427Strong17.F2427Strong2.excluded
#print axioms all_closed
end ShanDenseSearch.Historical2537
