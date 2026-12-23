import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_1_1_2 : CutState := ⟨18,[8736,4624,1544,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10244,10248,10256]),(false,[137,4105,8201]),(false,[145,1041,8209]),(false,[161,1057,4129]),(false,[193,1089,8257]),(false,[138,2058,4106]),(false,[146,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,8260]),(false,[]),(false,[1104,8272]),(false,[224,1120,4192])],3,10⟩
theorem w2428_empty_2560_0_0_1_1_2 : frontier 4 4 w2428_state_2560_0_0_1_1_2 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_1_1_2 : cutEval 4 w2428_state_2560_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_0_1_1_2]
  rfl
#print axioms w2428_closed_2560_0_0_1_1_2
end ShanDenseSearch
