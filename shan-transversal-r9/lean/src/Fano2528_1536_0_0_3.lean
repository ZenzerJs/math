import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_0_3_0
import Fano2528_1536_0_0_3_1
import Fano2528_1536_0_0_3_2
import Fano2528_1536_0_0_3_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_3 : CutState := ⟨20,[2576,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4616,4640]),(true,[8705,8708,8712,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[584,2120,4168]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,11⟩
theorem w2528_kids_1536_0_0_3 : frontier 4 1 w2528_state_1536_0_0_3 = [w2528_state_1536_0_0_3_0,w2528_state_1536_0_0_3_1,w2528_state_1536_0_0_3_2,w2528_state_1536_0_0_3_3] := by decide +kernel
theorem w2528_closed_1536_0_0_3 : cutEval 4 w2528_state_1536_0_0_3 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_0_3]
  simp [w2528_closed_1536_0_0_3_0,w2528_closed_1536_0_0_3_1,w2528_closed_1536_0_0_3_2,w2528_closed_1536_0_0_3_3]
#print axioms w2528_closed_1536_0_0_3
end ShanDenseSearch
