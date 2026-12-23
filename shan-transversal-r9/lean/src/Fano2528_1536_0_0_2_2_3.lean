import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_2_2_3 : CutState := ⟨18,[4640,2568,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160]),(true,[10244,10256,10272]),(false,[137,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[200,1096,4168]),(false,[592,2128,4176]),(false,[2144])],4,11⟩
theorem w2528_empty_1536_0_0_2_2_3 : frontier 4 1 w2528_state_1536_0_0_2_2_3 = [] := by decide +kernel
theorem w2528_closed_1536_0_0_2_2_3 : cutEval 4 w2528_state_1536_0_0_2_2_3 = false := by
  rw [← frontier_correct 4 1,w2528_empty_1536_0_0_2_2_3]
  rfl
#print axioms w2528_closed_1536_0_0_2_2_3
end ShanDenseSearch
