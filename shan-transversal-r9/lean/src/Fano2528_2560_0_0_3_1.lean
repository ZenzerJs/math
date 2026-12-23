import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_2560_0_0_3_1_0
import Fano2528_2560_0_0_3_1_1
import Fano2528_2560_0_0_3_1_2
import Fano2528_2560_0_0_3_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_3_1 : CutState := ⟨19,[4616,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9220,9224,9232]),(true,[6146,6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[137,1033,8201]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[193,1089,8257]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[200,1096,8264]),(false,[208,592,1104,4176]),(false,[224,2144,4192])],4,11⟩
theorem w2528_kids_2560_0_0_3_1 : frontier 4 1 w2528_state_2560_0_0_3_1 = [w2528_state_2560_0_0_3_1_0,w2528_state_2560_0_0_3_1_1,w2528_state_2560_0_0_3_1_2,w2528_state_2560_0_0_3_1_3] := by decide +kernel
theorem w2528_closed_2560_0_0_3_1 : cutEval 4 w2528_state_2560_0_0_3_1 = false := by
  rw [← frontier_correct 4 1,w2528_kids_2560_0_0_3_1]
  simp [w2528_closed_2560_0_0_3_1_0,w2528_closed_2560_0_0_3_1_1,w2528_closed_2560_0_0_3_1_2,w2528_closed_2560_0_0_3_1_3]
#print axioms w2528_closed_2560_0_0_3_1
end ShanDenseSearch
