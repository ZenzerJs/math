import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_0_1_1_2_3 : CutState := ⟨13,[9232,8736,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[]),(false,[292,1060]),(false,[324,8260]),(false,[592]),(false,[1120])],1,10⟩
theorem w2437_empty_3_0_0_1_1_2_3 : frontier 4 2 w2437_state_3_0_0_1_1_2_3 = [] := by decide +kernel
theorem w2437_closed_3_0_0_1_1_2_3 : cutEval 4 w2437_state_3_0_0_1_1_2_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_3_0_0_1_1_2_3]
  rfl
#print axioms w2437_closed_3_0_0_1_1_2_3
end ShanDenseSearch
