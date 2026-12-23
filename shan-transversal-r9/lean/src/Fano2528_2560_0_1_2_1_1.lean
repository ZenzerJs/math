import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_2_1_1 : CutState := ⟨18,[8708,4610,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10242,10256,10272]),(false,[137,521,1033,4105]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[577,1089]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[2116,4164]),(false,[200,584,1096,4168]),(false,[208,336,2128,8272]),(false,[1120,8288])],3,11⟩
theorem w2528_empty_2560_0_1_2_1_1 : frontier 4 4 w2528_state_2560_0_1_2_1_1 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_2_1_1 : cutEval 4 w2528_state_2560_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_1_2_1_1]
  rfl
#print axioms w2528_closed_2560_0_1_2_1_1
end ShanDenseSearch
