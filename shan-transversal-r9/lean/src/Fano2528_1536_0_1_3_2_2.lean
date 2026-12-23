import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_3_2_2 : CutState := ⟨18,[8736,4612,2576,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9232]),(true,[6146,6152,6176]),(true,[10242,10244]),(false,[137,521,1033,4105]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[193,577,1089,4161]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[584]),(false,[1104,8272]),(false,[2144])],3,11⟩
theorem w2528_empty_1536_0_1_3_2_2 : frontier 4 4 w2528_state_1536_0_1_3_2_2 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_3_2_2 : cutEval 4 w2528_state_1536_0_1_3_2_2 = false := by
  rw [← frontier_correct 4 4,w2528_empty_1536_0_1_3_2_2]
  rfl
#print axioms w2528_closed_1536_0_1_3_2_2
end ShanDenseSearch
