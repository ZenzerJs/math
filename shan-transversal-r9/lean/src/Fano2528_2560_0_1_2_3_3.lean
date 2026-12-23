import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_2_3_3 : CutState := ⟨18,[8736,4616,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9220]),(true,[6146,6148,6160]),(true,[10242,10244,10256]),(false,[137,1033]),(false,[145,4113,8209]),(false,[161,1057,4129]),(false,[193,577,1089,4161,8257]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1096]),(false,[]),(false,[1120])],3,11⟩
theorem w2528_empty_2560_0_1_2_3_3 : frontier 4 6 w2528_state_2560_0_1_2_3_3 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_2_3_3 : cutEval 4 w2528_state_2560_0_1_2_3_3 = false := by
  rw [← frontier_correct 4 6,w2528_empty_2560_0_1_2_3_3]
  rfl
#print axioms w2528_closed_2560_0_1_2_3_3
end ShanDenseSearch
