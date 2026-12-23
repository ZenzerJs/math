import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_1_4_2_0
import Fano2528_1536_0_1_4_2_1
import Fano2528_1536_0_1_4_2_2
import Fano2528_1536_0_1_4_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_4_2 : CutState := ⟨19,[4612,2592,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[584,2120,4168]),(false,[2128]),(false,[224,352,1120,8288])],4,11⟩
theorem w2528_kids_1536_0_1_4_2 : frontier 4 1 w2528_state_1536_0_1_4_2 = [w2528_state_1536_0_1_4_2_0,w2528_state_1536_0_1_4_2_1,w2528_state_1536_0_1_4_2_2,w2528_state_1536_0_1_4_2_3] := by decide +kernel
theorem w2528_closed_1536_0_1_4_2 : cutEval 4 w2528_state_1536_0_1_4_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_1_4_2]
  simp [w2528_closed_1536_0_1_4_2_0,w2528_closed_1536_0_1_4_2_1,w2528_closed_1536_0_1_4_2_2,w2528_closed_1536_0_1_4_2_3]
#print axioms w2528_closed_1536_0_1_4_2
end ShanDenseSearch
