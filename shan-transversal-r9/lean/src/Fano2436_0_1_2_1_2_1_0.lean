import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_1_2_1_2_1_0_0
import Fano2436_0_1_2_1_2_1_0_1
import Fano2436_0_1_2_1_2_1_0_2
import Fano2436_0_1_2_1_2_1_0_3
import Fano2436_0_1_2_1_2_1_0_4
import Fano2436_0_1_2_1_2_1_0_5
import Fano2436_0_1_2_1_2_1_0_6
import Fano2436_0_1_2_1_2_1_0_7
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_1_0 : CutState := ⟨12,[6152,9220,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[194,578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208]),(false,[224])],0,11⟩
theorem w2436_frontier_0_1_2_1_2_1_0 : frontier 4 1 w2436_state_0_1_2_1_2_1_0 = [w2436_state_0_1_2_1_2_1_0_0, w2436_state_0_1_2_1_2_1_0_1, w2436_state_0_1_2_1_2_1_0_2, w2436_state_0_1_2_1_2_1_0_3, w2436_state_0_1_2_1_2_1_0_4, w2436_state_0_1_2_1_2_1_0_5, w2436_state_0_1_2_1_2_1_0_6, w2436_state_0_1_2_1_2_1_0_7] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_1_0 : cutEval 4 w2436_state_0_1_2_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_1_2_1_2_1_0]
  simp [w2436_closed_0_1_2_1_2_1_0_0, w2436_closed_0_1_2_1_2_1_0_1, w2436_closed_0_1_2_1_2_1_0_2, w2436_closed_0_1_2_1_2_1_0_3, w2436_closed_0_1_2_1_2_1_0_4, w2436_closed_0_1_2_1_2_1_0_5, w2436_closed_0_1_2_1_2_1_0_6, w2436_closed_0_1_2_1_2_1_0_7]
#print axioms w2436_closed_0_1_2_1_2_1_0
end ShanDenseSearch
