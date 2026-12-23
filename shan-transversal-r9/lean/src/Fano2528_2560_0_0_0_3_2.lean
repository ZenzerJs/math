import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_0_3_2 : CutState := ⟨18,[8720,4640,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[9220,9224,9248]),(true,[6146,6152,6160]),(true,[10244,10248,10272]),(false,[137,4105,8201]),(false,[145,4113]),(false,[161,8225]),(false,[193,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[]),(false,[584,1096]),(false,[208,1104,2128,4176]),(false,[1120,8288])],3,11⟩
theorem w2528_empty_2560_0_0_0_3_2 : frontier 4 4 w2528_state_2560_0_0_0_3_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_0_3_2 : cutEval 4 w2528_state_2560_0_0_0_3_2 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_0_0_3_2]
  rfl
#print axioms w2528_closed_2560_0_0_0_3_2
end ShanDenseSearch
