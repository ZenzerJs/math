import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_1_1_0 : CutState := ⟨18,[8705,4624,1544,8450,2305,7,56,896,3200,12416,5376],[(true,[9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10256,10272]),(false,[137,4105]),(false,[145,1041]),(false,[161,1057,4129]),(false,[193,1089]),(false,[138,2058,4106]),(false,[146,1042,2066]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,608,1120,4192])],3,10⟩
theorem w2428_empty_2560_0_0_1_1_0 : frontier 4 4 w2428_state_2560_0_0_1_1_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_1_1_0 : cutEval 4 w2428_state_2560_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_0_1_1_0]
  rfl
#print axioms w2428_closed_2560_0_0_1_1_0
end ShanDenseSearch
