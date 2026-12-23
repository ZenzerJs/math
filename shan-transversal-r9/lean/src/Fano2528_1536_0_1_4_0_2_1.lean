import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_4_0_2_1 : CutState := ⟨17,[9218,8720,4609,2592,8456,2305,7,56,896,3200,12416,5376],[(true,[6146,6152,6160]),(true,[10244]),(false,[137,1033]),(false,[145,1041]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,522,2058,4106]),(false,[146,274,2066,4114]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[]),(false,[584]),(false,[2128]),(false,[1120,8288])],2,11⟩
theorem w2528_empty_1536_0_1_4_0_2_1 : frontier 4 7 w2528_state_1536_0_1_4_0_2_1 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_4_0_2_1 : cutEval 4 w2528_state_1536_0_1_4_0_2_1 = false := by
  rw [← frontier_correct 4 7,w2528_empty_1536_0_1_4_0_2_1]
  rfl
#print axioms w2528_closed_1536_0_1_4_0_2_1
end ShanDenseSearch
