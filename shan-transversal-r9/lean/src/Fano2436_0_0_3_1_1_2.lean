import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_1_1_2 : CutState := ⟨13,[9220,4624,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[266,2058,4106,8202]),(false,[146,1042]),(false,[1058]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[148,2068]),(false,[164]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[1120])],1,11⟩
theorem w2436_frontier_0_0_3_1_1_2 : frontier 4 4 w2436_state_0_0_3_1_1_2 = [] := by decide +kernel
theorem w2436_closed_0_0_3_1_1_2 : cutEval 4 w2436_state_0_0_3_1_1_2 = false := by
  rw [← frontier_correct 4 4, w2436_frontier_0_0_3_1_1_2]
  rfl
#print axioms w2436_closed_0_0_3_1_1_2
end ShanDenseSearch
