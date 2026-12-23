import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_3_0_1 : CutState := ⟨18,[8708,4610,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,2082]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[200,584,1096,4168,8264]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],3,10⟩
theorem w2428_empty_2560_0_0_3_0_1 : frontier 4 1 w2428_state_2560_0_0_3_0_1 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_3_0_1 : cutEval 4 w2428_state_2560_0_0_3_0_1 = false := by
  rw [← frontier_correct 4 1,w2428_empty_2560_0_0_3_0_1]
  rfl
#print axioms w2428_closed_2560_0_0_3_0_1
end ShanDenseSearch
