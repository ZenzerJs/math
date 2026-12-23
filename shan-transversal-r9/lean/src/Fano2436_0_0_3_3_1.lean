import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_3_1 : CutState := ⟨14,[4624,1568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6176]),(false,[145,1041]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[224])],2,11⟩
theorem w2436_frontier_0_0_3_3_1 : frontier 4 5 w2436_state_0_0_3_3_1 = [] := by decide +kernel
theorem w2436_closed_0_0_3_3_1 : cutEval 4 w2436_state_0_0_3_3_1 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_3_3_1]
  rfl
#print axioms w2436_closed_0_0_3_3_1
end ShanDenseSearch
