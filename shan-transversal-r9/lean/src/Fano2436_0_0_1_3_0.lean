import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_3_0 : CutState := ⟨14,[4612,1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232]),(true,[6152,6176]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042]),(false,[162]),(false,[]),(false,[140,1036,2060]),(false,[148,1044]),(false,[164,2084]),(false,[196,2116]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],2,11⟩
theorem w2436_frontier_0_0_1_3_0 : frontier 4 5 w2436_state_0_0_1_3_0 = [] := by decide +kernel
theorem w2436_closed_0_0_1_3_0 : cutEval 4 w2436_state_0_0_1_3_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_1_3_0]
  rfl
#print axioms w2436_closed_0_0_1_3_0
end ShanDenseSearch
