import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_3_0_3 : CutState := ⟨18,[8720,4610,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9224]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,4113]),(false,[161,4129,8225]),(false,[193,1089]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,2082]),(false,[194,2114]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,4116]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[584,1096,8264]),(false,[208,1104,4176]),(false,[8288])],3,10⟩
theorem w2428_empty_2560_0_0_3_0_3 : frontier 4 8 w2428_state_2560_0_0_3_0_3 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_3_0_3 : cutEval 4 w2428_state_2560_0_0_3_0_3 = false := by
  rw [← frontier_correct 4 8,w2428_empty_2560_0_0_3_0_3]
  rfl
#print axioms w2428_closed_2560_0_0_3_0_3
end ShanDenseSearch
