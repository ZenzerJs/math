import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_3_1_1_2 : CutState := ⟨13,[9232,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,4113]),(false,[545,1057,2081,4129]),(false,[138,1034,8202]),(false,[]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[]),(false,[324,2116]),(false,[208,4176]),(false,[608])],1,10⟩
theorem w2437_empty_3_1_0_3_1_1_2 : frontier 4 2 w2437_state_3_1_0_3_1_1_2 = [] := by decide +kernel
theorem w2437_closed_3_1_0_3_1_1_2 : cutEval 4 w2437_state_3_1_0_3_1_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_3_1_0_3_1_1_2]
  rfl
#print axioms w2437_closed_3_1_0_3_1_1_2
end ShanDenseSearch
