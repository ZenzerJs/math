import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_1_1_2_0
import Fano2528_2560_0_1_1_2_1
import Fano2528_2560_0_1_1_2_2
import Fano2528_2560_0_1_1_2_3
import Fano2528_2560_0_1_1_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_2 : CutState := ⟨19,[4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[137,4105]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,577,1089,4161]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,11⟩
theorem w2528_kids_2560_0_1_1_2 : frontier 4 1 w2528_state_2560_0_1_1_2 = [w2528_state_2560_0_1_1_2_0,w2528_state_2560_0_1_1_2_1,w2528_state_2560_0_1_1_2_2,w2528_state_2560_0_1_1_2_3,w2528_state_2560_0_1_1_2_4] := by decide +kernel
theorem w2528_closed_2560_0_1_1_2 : cutEval 4 w2528_state_2560_0_1_1_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_1_1_2]
  simp [w2528_closed_2560_0_1_1_2_0,w2528_closed_2560_0_1_1_2_1,w2528_closed_2560_0_1_1_2_2,w2528_closed_2560_0_1_1_2_3,w2528_closed_2560_0_1_1_2_4]
#print axioms w2528_closed_2560_0_1_1_2
end ShanDenseSearch
