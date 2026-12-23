import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_0_3_2_0_1 : CutState := ⟨11,[1041,10242,6160,8736,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,1034,4106]),(false,[530]),(false,[162,4130]),(false,[194,4162]),(false,[140,1036]),(false,[8212]),(false,[2084]),(false,[2116]),(false,[]),(false,[2144])],0,9⟩
theorem w2437_empty_0_0_2_2_0_3_2_0_1 : frontier 4 4 w2437_state_0_0_2_2_0_3_2_0_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_0_3_2_0_1 : cutEval 4 w2437_state_0_0_2_2_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_0_2_2_0_3_2_0_1]
  rfl
#print axioms w2437_closed_0_0_2_2_0_3_2_0_1
end ShanDenseSearch
