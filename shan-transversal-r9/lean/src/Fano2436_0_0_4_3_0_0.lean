import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_4_3_0_0 : CutState := ⟨13,[9217,4609,1568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,8210]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,8212]),(false,[164,2084,4132]),(false,[196]),(false,[208,1104,8272]),(false,[224,2144,4192])],1,11⟩
theorem w2436_frontier_0_0_4_3_0_0 : frontier 4 5 w2436_state_0_0_4_3_0_0 = [] := by decide +kernel
theorem w2436_closed_0_0_4_3_0_0 : cutEval 4 w2436_state_0_0_4_3_0_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_4_3_0_0]
  rfl
#print axioms w2436_closed_0_0_4_3_0_0
end ShanDenseSearch
