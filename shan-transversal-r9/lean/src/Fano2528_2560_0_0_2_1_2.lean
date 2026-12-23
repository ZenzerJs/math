import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_2_1_2 : CutState := ⟨18,[8736,4616,1552,8450,2305,7,56,896,3200,12416,5376],[(true,[9217,9220,9224]),(true,[6146,6148,6160,6176]),(true,[10244,10248,10256]),(false,[137,1033,8201]),(false,[145,4113,8209]),(false,[161,1057,4129]),(false,[193,1089,8257]),(false,[138,1034,2058]),(false,[146,2066,4114]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,8260]),(false,[1096,8264]),(false,[]),(false,[224,1120,4192])],3,11⟩
theorem w2528_empty_2560_0_0_2_1_2 : frontier 4 4 w2528_state_2560_0_0_2_1_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_2_1_2 : cutEval 4 w2528_state_2560_0_0_2_1_2 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_0_2_1_2]
  rfl
#print axioms w2528_closed_2560_0_0_2_1_2
end ShanDenseSearch
