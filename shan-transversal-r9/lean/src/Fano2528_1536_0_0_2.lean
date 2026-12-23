import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2528_1536_0_0_2_0
import Fano2528_1536_0_0_2_1
import Fano2528_1536_0_0_2_2
import Fano2528_1536_0_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_2 : CutState := ⟨20,[2568,8450,2305,7,56,896,3200,12416,5376],[(true,[4610,4624,4640]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[137,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,1089,8257]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[200,328,1096,4168,8264]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,11⟩
theorem w2528_kids_1536_0_0_2 : frontier 4 1 w2528_state_1536_0_0_2 = [w2528_state_1536_0_0_2_0,w2528_state_1536_0_0_2_1,w2528_state_1536_0_0_2_2,w2528_state_1536_0_0_2_3] := by decide +kernel
theorem w2528_closed_1536_0_0_2 : cutEval 4 w2528_state_1536_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2528_kids_1536_0_0_2]
  simp [w2528_closed_1536_0_0_2_0,w2528_closed_1536_0_0_2_1,w2528_closed_1536_0_0_2_2,w2528_closed_1536_0_0_2_3]
#print axioms w2528_closed_1536_0_0_2
end ShanDenseSearch
