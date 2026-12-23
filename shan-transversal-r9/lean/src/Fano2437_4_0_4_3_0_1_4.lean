import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_3_0_1_4 : CutState := ⟨13,[8708,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_4_0_4_3_0_1_4 : frontier 4 1 w2437_state_4_0_4_3_0_1_4 = [] := by decide +kernel
theorem w2437_closed_4_0_4_3_0_1_4 : cutEval 4 w2437_state_4_0_4_3_0_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_4_3_0_1_4]
  rfl
#print axioms w2437_closed_4_0_4_3_0_1_4
end ShanDenseSearch
