import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_2_1_0_1_1_0
import Fano2437_7_0_2_1_0_1_1_1
import Fano2437_7_0_2_1_0_1_1_2
import Fano2437_7_0_2_1_0_1_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_1_1 : CutState := ⟨13,[6152,9218,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208]),(false,[224])],1,10⟩
theorem w2437_kids_7_0_2_1_0_1_1 : frontier 4 1 w2437_state_7_0_2_1_0_1_1 = [w2437_state_7_0_2_1_0_1_1_0,w2437_state_7_0_2_1_0_1_1_1,w2437_state_7_0_2_1_0_1_1_2,w2437_state_7_0_2_1_0_1_1_3] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_1_1 : cutEval 4 w2437_state_7_0_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_2_1_0_1_1]
  simp [w2437_closed_7_0_2_1_0_1_1_0,w2437_closed_7_0_2_1_0_1_1_1,w2437_closed_7_0_2_1_0_1_1_2,w2437_closed_7_0_2_1_0_1_1_3]
#print axioms w2437_closed_7_0_2_1_0_1_1
end ShanDenseSearch
