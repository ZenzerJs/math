import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_1536_0_1_1_0_1 : CutState := ⟨18,[8720,4609,2564,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10272]),(false,[137,1033]),(false,[145,1041]),(false,[161,1057,8225]),(false,[]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,546,1058,2082,4130,8226]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[584,1096]),(false,[208,336,1104,2128]),(false,[1120,8288])],3,11⟩
theorem w2528_empty_1536_0_1_1_0_1 : frontier 4 4 w2528_state_1536_0_1_1_0_1 = [] := by decide +kernel
theorem w2528_closed_1536_0_1_1_0_1 : cutEval 4 w2528_state_1536_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 4,w2528_empty_1536_0_1_1_0_1]
  rfl
#print axioms w2528_closed_1536_0_1_1_0_1
end ShanDenseSearch
