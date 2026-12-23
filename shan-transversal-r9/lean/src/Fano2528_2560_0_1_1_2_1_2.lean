import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_2_1_2 : CutState := ⟨17,[9232,8706,4612,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6146,6160]),(true,[10244,10272]),(false,[137,4105]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[577,1089]),(false,[2058,4106]),(false,[146,274,2066,4114]),(false,[290,1058,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,2068]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[]),(false,[208]),(false,[1120,8288])],2,11⟩
theorem w2528_empty_2560_0_1_1_2_1_2 : frontier 4 3 w2528_state_2560_0_1_1_2_1_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_1_2_1_2 : cutEval 4 w2528_state_2560_0_1_1_2_1_2 = false := by
  rw [← frontier_correct 4 3,w2528_empty_2560_0_1_1_2_1_2]
  rfl
#print axioms w2528_closed_2560_0_1_1_2_1_2
end ShanDenseSearch
