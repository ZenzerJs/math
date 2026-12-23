import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_3_2_1 : CutState := ⟨18,[8708,4624,1568,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9224,9232]),(true,[6146,6148,6152,6176]),(true,[10248,10256,10272]),(false,[137,521,1033,4105,8201]),(false,[145,1041,8209]),(false,[161,4129,8225]),(false,[1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066]),(false,[162,2082,4130]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068]),(false,[164,292,2084,4132]),(false,[196,324,2116]),(false,[200,584,1096,4168]),(false,[208,1104,8272]),(false,[224,2144,4192])],3,10⟩
theorem w2428_empty_2560_0_0_3_2_1 : frontier 4 4 w2428_state_2560_0_0_3_2_1 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_3_2_1 : cutEval 4 w2428_state_2560_0_0_3_2_1 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_0_3_2_1]
  rfl
#print axioms w2428_closed_2560_0_0_3_2_1
end ShanDenseSearch
