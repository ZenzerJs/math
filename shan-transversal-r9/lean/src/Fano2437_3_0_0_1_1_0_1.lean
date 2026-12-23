import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_0_1_1_0_1 : CutState := ⟨13,[9224,8705,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,10⟩
theorem w2437_empty_3_0_0_1_1_0_1 : frontier 4 2 w2437_state_3_0_0_1_1_0_1 = [] := by decide +kernel
theorem w2437_closed_3_0_0_1_1_0_1 : cutEval 4 w2437_state_3_0_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_3_0_0_1_1_0_1]
  rfl
#print axioms w2437_closed_3_0_0_1_1_0_1
end ShanDenseSearch
