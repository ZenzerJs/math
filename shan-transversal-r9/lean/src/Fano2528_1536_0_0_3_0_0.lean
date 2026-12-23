import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_3_0_0 : CutState := ⟨18,[8705,4610,2576,8450,2305,7,56,896,3200,12416,5376],[(true,[9224,9232,9248]),(true,[6148,6152,6176]),(true,[10244,10248,10272]),(false,[137,1033,4105]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[193,1089]),(false,[138,1034,2058]),(false,[146,1042]),(false,[162,1058,2082]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[584,2120,4168]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,11⟩
theorem w2528_empty_1536_0_0_3_0_0 : frontier 4 3 w2528_state_1536_0_0_3_0_0 = [] := by decide +kernel
theorem w2528_closed_1536_0_0_3_0_0 : cutEval 4 w2528_state_1536_0_0_3_0_0 = false := by
  rw [← frontier_correct 4 3,w2528_empty_1536_0_0_3_0_0]
  rfl
#print axioms w2528_closed_1536_0_0_3_0_0
end ShanDenseSearch
