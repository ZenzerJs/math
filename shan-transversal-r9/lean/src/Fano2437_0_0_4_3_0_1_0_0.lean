import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_4_3_0_1_0_0 : CutState := ⟨12,[10248,6146,8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem w2437_empty_0_0_4_3_0_1_0_0 : frontier 4 5 w2437_state_0_0_4_3_0_1_0_0 = [] := by decide +kernel
theorem w2437_closed_0_0_4_3_0_1_0_0 : cutEval 4 w2437_state_0_0_4_3_0_1_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_0_0_4_3_0_1_0_0]
  rfl
#print axioms w2437_closed_0_0_4_3_0_1_0_0
end ShanDenseSearch
