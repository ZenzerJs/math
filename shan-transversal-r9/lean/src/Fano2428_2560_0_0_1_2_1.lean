import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_0_1_2_1 : CutState := ⟨18,[8708,4640,1544,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10248,10256,10272]),(false,[137,4105,8201]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[1089,8257]),(false,[138,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084]),(false,[196,324,2116]),(false,[200,2120,4168]),(false,[208,592,1104,4176]),(false,[224,1120,8288])],3,10⟩
theorem w2428_empty_2560_0_0_1_2_1 : frontier 4 4 w2428_state_2560_0_0_1_2_1 = [] := by decide +kernel
theorem w2428_closed_2560_0_0_1_2_1 : cutEval 4 w2428_state_2560_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 4,w2428_empty_2560_0_0_1_2_1]
  rfl
#print axioms w2428_closed_2560_0_0_1_2_1
end ShanDenseSearch
