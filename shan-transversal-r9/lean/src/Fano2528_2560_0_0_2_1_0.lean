import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_2_1_0 : CutState := ⟨18,[8705,4616,1552,8450,2305,7,56,896,3200,12416,5376],[(true,[9220,9224,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[137,1033]),(false,[145,4113]),(false,[161,1057,4129]),(false,[193,1089]),(false,[138,1034,2058]),(false,[146,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[8260]),(false,[200,1096,8264]),(false,[208,2128,4176]),(false,[224,608,1120,4192])],3,11⟩
theorem w2528_empty_2560_0_0_2_1_0 : frontier 4 4 w2528_state_2560_0_0_2_1_0 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_2_1_0 : cutEval 4 w2528_state_2560_0_0_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_0_2_1_0]
  rfl
#print axioms w2528_closed_2560_0_0_2_1_0
end ShanDenseSearch
