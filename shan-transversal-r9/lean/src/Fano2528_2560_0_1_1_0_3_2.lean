import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_1_1_0_3_2 : CutState := ⟨17,[9220,8736,4609,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10242,10256]),(false,[137]),(false,[145,1041,8209]),(false,[161,1057]),(false,[193,1089,8257]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,1058,2082,4130]),(false,[]),(false,[140,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[1104,8272]),(false,[224,1120])],2,11⟩
theorem w2528_empty_2560_0_1_1_0_3_2 : frontier 4 3 w2528_state_2560_0_1_1_0_3_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_1_1_0_3_2 : cutEval 4 w2528_state_2560_0_1_1_0_3_2 = false := by
  rw [← frontier_correct 4 3,w2528_empty_2560_0_1_1_0_3_2]
  rfl
#print axioms w2528_closed_2560_0_1_1_0_3_2
end ShanDenseSearch
