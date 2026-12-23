import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_0_1_1_0 : CutState := ⟨18,[8705,4616,2564,8450,2305,7,56,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6146,6160,6176]),(true,[10248,10256,10272]),(false,[137,1033]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[8260]),(false,[200,328,1096,2120,8264]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem w2528_empty_1536_0_0_1_1_0 : frontier 4 3 w2528_state_1536_0_0_1_1_0 = [] := by decide +kernel
theorem w2528_closed_1536_0_0_1_1_0 : cutEval 4 w2528_state_1536_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 3,w2528_empty_1536_0_0_1_1_0]
  rfl
#print axioms w2528_closed_1536_0_0_1_1_0
end ShanDenseSearch
