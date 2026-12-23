import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_3_0_1 : CutState := ⟨18,[8708,4609,1568,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10256,10272]),(false,[137,1033]),(false,[145,1041,8209]),(false,[161,8225]),(false,[1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[200,584,1096,4168]),(false,[1104,8272]),(false,[224,352,2144,8288])],3,11⟩
theorem w2528_empty_2560_0_1_3_0_1 : frontier 4 3 w2528_state_2560_0_1_3_0_1 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_3_0_1 : cutEval 4 w2528_state_2560_0_1_3_0_1 = false := by
  rw [← frontier_correct 4 3,w2528_empty_2560_0_1_3_0_1]
  rfl
#print axioms w2528_closed_2560_0_1_3_0_1
end ShanDenseSearch
