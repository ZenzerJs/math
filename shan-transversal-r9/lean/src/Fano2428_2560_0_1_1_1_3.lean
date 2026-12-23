import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_1_3 : CutState := ⟨18,[8736,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[137,4105]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[193,577,1089,4161]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[2116,4164]),(false,[]),(false,[1104,8272]),(false,[224,1120])],3,10⟩
theorem w2428_empty_2560_0_1_1_1_3 : frontier 4 3 w2428_state_2560_0_1_1_1_3 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_1_3 : cutEval 4 w2428_state_2560_0_1_1_1_3 = false := by
  rw [← frontier_correct 4 3,w2428_empty_2560_0_1_1_1_3]
  rfl
#print axioms w2428_closed_2560_0_1_1_1_3
end ShanDenseSearch
