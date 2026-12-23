import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_1_4_3_0
import Fano2528_1536_0_1_4_3_1
import Fano2528_1536_0_1_4_3_2
import Fano2528_1536_0_1_4_3_3
import Fano2528_1536_0_1_4_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_4_3 : CutState := ⟨19,[4616,2592,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256]),(false,[137,1033]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161,8257]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2120]),(false,[]),(false,[224,1120])],4,11⟩
theorem w2528_kids_1536_0_1_4_3 : frontier 4 1 w2528_state_1536_0_1_4_3 = [w2528_state_1536_0_1_4_3_0,w2528_state_1536_0_1_4_3_1,w2528_state_1536_0_1_4_3_2,w2528_state_1536_0_1_4_3_3,w2528_state_1536_0_1_4_3_4] := by decide +kernel
theorem w2528_closed_1536_0_1_4_3 : cutEval 4 w2528_state_1536_0_1_4_3 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_1_4_3]
  simp [w2528_closed_1536_0_1_4_3_0,w2528_closed_1536_0_1_4_3_1,w2528_closed_1536_0_1_4_3_2,w2528_closed_1536_0_1_4_3_3,w2528_closed_1536_0_1_4_3_4]
#print axioms w2528_closed_1536_0_1_4_3
end ShanDenseSearch
