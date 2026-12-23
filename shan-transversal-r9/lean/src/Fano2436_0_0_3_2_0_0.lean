import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_2_0_0 : CutState := ⟨13,[9217,4609,1552,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,2066,4114]),(false,[162,1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,1060,8228]),(false,[196]),(false,[208,2128,4176]),(false,[224,1120,8288])],1,11⟩
theorem w2436_frontier_0_0_3_2_0_0 : frontier 4 5 w2436_state_0_0_3_2_0_0 = [] := by decide +kernel
theorem w2436_closed_0_0_3_2_0_0 : cutEval 4 w2436_state_0_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_3_2_0_0]
  rfl
#print axioms w2436_closed_0_0_3_2_0_0
end ShanDenseSearch
