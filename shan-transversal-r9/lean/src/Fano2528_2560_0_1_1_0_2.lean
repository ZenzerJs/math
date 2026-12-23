import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_1_1_0_2_0
import Fano2528_2560_0_1_1_0_2_1
import Fano2528_2560_0_1_1_0_2_2
import Fano2528_2560_0_1_1_0_2_3
import Fano2528_2560_0_1_1_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_0_2 : CutState := ⟨18,[8720,4609,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[137]),(false,[145,1041]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[]),(false,[208,1104]),(false,[1120,8288])],3,11⟩
theorem w2528_kids_2560_0_1_1_0_2 : frontier 4 1 w2528_state_2560_0_1_1_0_2 = [w2528_state_2560_0_1_1_0_2_0,w2528_state_2560_0_1_1_0_2_1,w2528_state_2560_0_1_1_0_2_2,w2528_state_2560_0_1_1_0_2_3,w2528_state_2560_0_1_1_0_2_4] := by decide +kernel
theorem w2528_closed_2560_0_1_1_0_2 : cutEval 4 w2528_state_2560_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_1_1_0_2]
  simp [w2528_closed_2560_0_1_1_0_2_0,w2528_closed_2560_0_1_1_0_2_1,w2528_closed_2560_0_1_1_0_2_2,w2528_closed_2560_0_1_1_0_2_3,w2528_closed_2560_0_1_1_0_2_4]
#print axioms w2528_closed_2560_0_1_1_0_2
end ShanDenseSearch
