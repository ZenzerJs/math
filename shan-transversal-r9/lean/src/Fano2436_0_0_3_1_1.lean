import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_0_3_1_1_0
import Fano2436_0_0_3_1_1_1
import Fano2436_0_0_3_1_1_2
import Fano2436_0_0_3_1_1_3
import Fano2436_0_0_3_1_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_3_1_1 : CutState := ⟨14,[4624,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[1120])],2,11⟩
theorem w2436_frontier_0_0_3_1_1 : frontier 4 1 w2436_state_0_0_3_1_1 = [w2436_state_0_0_3_1_1_0, w2436_state_0_0_3_1_1_1, w2436_state_0_0_3_1_1_2, w2436_state_0_0_3_1_1_3, w2436_state_0_0_3_1_1_4] := by decide +kernel
theorem w2436_closed_0_0_3_1_1 : cutEval 4 w2436_state_0_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_3_1_1]
  simp [w2436_closed_0_0_3_1_1_0, w2436_closed_0_0_3_1_1_1, w2436_closed_0_0_3_1_1_2, w2436_closed_0_0_3_1_1_3, w2436_closed_0_0_3_1_1_4]
#print axioms w2436_closed_0_0_3_1_1
end ShanDenseSearch
