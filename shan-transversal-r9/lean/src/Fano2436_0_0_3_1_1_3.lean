import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_1_1_3 : CutState := ⟨13,[9248,4624,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,1041]),(false,[161,545,4129]),(false,[266,2058,4106,8202]),(false,[146,1042]),(false,[162]),(false,[322,2114,4162,8258]),(false,[268,2060,4108,8204]),(false,[148,1044]),(false,[164]),(false,[324,2116,4164,8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem w2436_frontier_0_0_3_1_1_3 : frontier 4 1 w2436_state_0_0_3_1_1_3 = [] := by decide +kernel
theorem w2436_closed_0_0_3_1_1_3 : cutEval 4 w2436_state_0_0_3_1_1_3 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_3_1_1_3]
  rfl
#print axioms w2436_closed_0_0_3_1_1_3
end ShanDenseSearch
