import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_4_0_2_2 : CutState := ⟨17,[9220,8720,4609,2592,8456,2305,7,56,896,3200,12416,5376],[(true,[6148,6152,6160]),(true,[10242]),(false,[137,1033]),(false,[145,1041]),(false,[161,1057,8225]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[584]),(false,[2128]),(false,[1120,8288])],2,11⟩
theorem w2528_empty_1536_0_1_4_0_2_2 : frontier 4 7 w2528_state_1536_0_1_4_0_2_2 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_4_0_2_2 : cutEval 4 w2528_state_1536_0_1_4_0_2_2 = false := by
  rw [← frontier_correct 4 7,w2528_empty_1536_0_1_4_0_2_2]
  rfl
#print axioms w2528_closed_1536_0_1_4_0_2_2
end ShanDenseSearch
