import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_2_0_2 : CutState := ⟨18,[8712,4610,1552,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[137,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[193,1089]),(false,[138,1034,2058]),(false,[146,2066]),(false,[162,1058,2082]),(false,[194,2114]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[200,1096,4168]),(false,[8272]),(false,[608,1120,8288])],3,11⟩
theorem w2528_empty_2560_0_0_2_0_2 : frontier 4 8 w2528_state_2560_0_0_2_0_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_2_0_2 : cutEval 4 w2528_state_2560_0_0_2_0_2 = false := by
  rw [← frontier_correct 4 8,w2528_empty_2560_0_0_2_0_2]
  rfl
#print axioms w2528_closed_2560_0_0_2_0_2
end ShanDenseSearch
