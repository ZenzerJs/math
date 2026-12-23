import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_2_1_0_2 : CutState := ⟨11,[8209,10242,6152,9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522,1034]),(false,[146,274,1042]),(false,[546]),(false,[]),(false,[140,268,524]),(false,[276]),(false,[2084]),(false,[2116]),(false,[336]),(false,[608,2144,4192])],0,9⟩
theorem w2437_empty_6_0_4_3_0_2_1_0_2 : frontier 4 4 w2437_state_6_0_4_3_0_2_1_0_2 = [] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_2_1_0_2 : cutEval 4 w2437_state_6_0_4_3_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_4_3_0_2_1_0_2]
  rfl
#print axioms w2437_closed_6_0_4_3_0_2_1_0_2
end ShanDenseSearch
