import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_2_0 : CutState := ⟨14,[4612,1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[6152,6160]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146]),(false,[1058]),(false,[]),(false,[140,1036,2060]),(false,[148,2068]),(false,[164,1060]),(false,[196,2116]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],2,11⟩
theorem w2436_frontier_0_0_1_2_0 : frontier 4 5 w2436_state_0_0_1_2_0 = [] := by decide +kernel
theorem w2436_closed_0_0_1_2_0 : cutEval 4 w2436_state_0_0_1_2_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_0_1_2_0]
  rfl
#print axioms w2436_closed_0_0_1_2_0
end ShanDenseSearch
