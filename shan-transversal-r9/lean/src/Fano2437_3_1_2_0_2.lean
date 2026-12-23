import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_2_0_2_0
import Fano2437_3_1_2_0_2_1
import Fano2437_3_1_2_0_2_2
import Fano2437_3_1_2_0_2_3
import Fano2437_3_1_2_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_2_0_2 : CutState := ⟨15,[4616,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],3,10⟩
theorem w2437_kids_3_1_2_0_2 : frontier 4 1 w2437_state_3_1_2_0_2 = [w2437_state_3_1_2_0_2_0,w2437_state_3_1_2_0_2_1,w2437_state_3_1_2_0_2_2,w2437_state_3_1_2_0_2_3,w2437_state_3_1_2_0_2_4] := by decide +kernel
theorem w2437_closed_3_1_2_0_2 : cutEval 4 w2437_state_3_1_2_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_2_0_2]
  simp [w2437_closed_3_1_2_0_2_0,w2437_closed_3_1_2_0_2_1,w2437_closed_3_1_2_0_2_2,w2437_closed_3_1_2_0_2_3,w2437_closed_3_1_2_0_2_4]
#print axioms w2437_closed_3_1_2_0_2
end ShanDenseSearch
