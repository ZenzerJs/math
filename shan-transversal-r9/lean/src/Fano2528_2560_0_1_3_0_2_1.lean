import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_3_0_2_1 : CutState := ⟨17,[9218,8720,4609,1568,8456,2305,7,56,896,3200,12416,5376],[(true,[6146,6152,6176]),(true,[10244,10272]),(false,[137,1033]),(false,[145,1041]),(false,[161,8225]),(false,[193,1089,8257]),(false,[138,522,2058,4106]),(false,[146,274,2066,4114]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,2084,4132,8228]),(false,[]),(false,[584,1096]),(false,[1104]),(false,[8288])],2,11⟩
theorem w2528_empty_2560_0_1_3_0_2_1 : frontier 4 7 w2528_state_2560_0_1_3_0_2_1 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_3_0_2_1 : cutEval 4 w2528_state_2560_0_1_3_0_2_1 = false := by
  rw [← frontier_correct 4 7,w2528_empty_2560_0_1_3_0_2_1]
  rfl
#print axioms w2528_closed_2560_0_1_3_0_2_1
end ShanDenseSearch
