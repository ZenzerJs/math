import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_2_0 : CutState := ⟨18,[8705,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[137,4105]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[193,1089,4161]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[]),(false,[140,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,11⟩
theorem w2528_empty_2560_0_1_1_2_0 : frontier 4 4 w2528_state_2560_0_1_1_2_0 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_1_2_0 : cutEval 4 w2528_state_2560_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_1_1_2_0]
  rfl
#print axioms w2528_closed_2560_0_1_1_2_0
end ShanDenseSearch
