import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_1_0_2_0
import Fano2528_1536_0_1_0_2_1
import Fano2528_1536_0_1_0_2_2
import Fano2528_1536_0_1_0_2_3
import Fano2528_1536_0_1_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_0_2 : CutState := ⟨19,[4616,2562,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6160,6176]),(true,[10244,10256,10272]),(false,[137,1033]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,4161]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116,4164]),(false,[200,1096,2120]),(false,[208,1104]),(false,[224,1120])],4,11⟩
theorem w2528_kids_1536_0_1_0_2 : frontier 4 1 w2528_state_1536_0_1_0_2 = [w2528_state_1536_0_1_0_2_0,w2528_state_1536_0_1_0_2_1,w2528_state_1536_0_1_0_2_2,w2528_state_1536_0_1_0_2_3,w2528_state_1536_0_1_0_2_4] := by decide +kernel
theorem w2528_closed_1536_0_1_0_2 : cutEval 4 w2528_state_1536_0_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_1_0_2]
  simp [w2528_closed_1536_0_1_0_2_0,w2528_closed_1536_0_1_0_2_1,w2528_closed_1536_0_1_0_2_2,w2528_closed_1536_0_1_0_2_3,w2528_closed_1536_0_1_0_2_4]
#print axioms w2528_closed_1536_0_1_0_2
end ShanDenseSearch
