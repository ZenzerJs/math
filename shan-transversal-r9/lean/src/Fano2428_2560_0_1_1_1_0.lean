import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_1_0 : CutState := ⟨18,[8705,4610,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[137,4105]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[193,1089,4161]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
theorem w2428_empty_2560_0_1_1_1_0 : frontier 4 4 w2428_state_2560_0_1_1_1_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_1_0 : cutEval 4 w2428_state_2560_0_1_1_1_0 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_1_1_1_0]
  rfl
#print axioms w2428_closed_2560_0_1_1_1_0
end ShanDenseSearch
