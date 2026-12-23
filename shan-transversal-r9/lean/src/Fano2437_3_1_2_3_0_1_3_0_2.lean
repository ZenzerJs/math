import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_2_3_0_1_3_0_2 : CutState := ⟨11,[1041,10241,9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[]),(false,[1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116]),(false,[336,8272]),(false,[2144])],0,9⟩
theorem w2437_empty_3_1_2_3_0_1_3_0_2 : frontier 4 5 w2437_state_3_1_2_3_0_1_3_0_2 = [] := by decide +kernel
theorem w2437_closed_3_1_2_3_0_1_3_0_2 : cutEval 4 w2437_state_3_1_2_3_0_1_3_0_2 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_1_2_3_0_1_3_0_2]
  rfl
#print axioms w2437_closed_3_1_2_3_0_1_3_0_2
end ShanDenseSearch
