import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_2_1_2 : CutState := ⟨18,[8736,4610,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218]),(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,1057,4129]),(false,[193,577,1089,4161]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[2116,4164]),(false,[584,1096]),(false,[8272]),(false,[1120])],3,10⟩
theorem w2428_empty_2560_0_1_2_1_2 : frontier 4 4 w2428_state_2560_0_1_2_1_2 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_2_1_2 : cutEval 4 w2428_state_2560_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_1_2_1_2]
  rfl
#print axioms w2428_closed_2560_0_1_2_1_2
end ShanDenseSearch
