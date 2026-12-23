import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_1_2_1_2_1_0
import Fano2436_0_1_2_1_2_1_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_1 : CutState := ⟨13,[9220,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem w2436_frontier_0_1_2_1_2_1 : frontier 4 1 w2436_state_0_1_2_1_2_1 = [w2436_state_0_1_2_1_2_1_0, w2436_state_0_1_2_1_2_1_1] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_1 : cutEval 4 w2436_state_0_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_1_2_1_2_1]
  simp [w2436_closed_0_1_2_1_2_1_0, w2436_closed_0_1_2_1_2_1_1]
#print axioms w2436_closed_0_1_2_1_2_1
end ShanDenseSearch
