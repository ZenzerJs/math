import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_3_4_0_0_1 : CutState := ⟨13,[6148,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,268,524,1036,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,10⟩
theorem w2437_empty_0_0_3_4_0_0_1 : frontier 4 6 w2437_state_0_0_3_4_0_0_1 = [] := by decide +kernel
theorem w2437_closed_0_0_3_4_0_0_1 : cutEval 4 w2437_state_0_0_3_4_0_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_0_0_3_4_0_0_1]
  rfl
#print axioms w2437_closed_0_0_3_4_0_0_1
end ShanDenseSearch
