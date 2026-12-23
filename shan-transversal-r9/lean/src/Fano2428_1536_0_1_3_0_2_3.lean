import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_1_3_0_2_3 : CutState := ⟨17,[9232,8736,4609,2576,8456,2305,7,56,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10244]),(false,[137,1033]),(false,[145]),(false,[161,1057]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[584]),(false,[]),(false,[])],2,10⟩
theorem w2428_empty_1536_0_1_3_0_2_3 : frontier 4 3 w2428_state_1536_0_1_3_0_2_3 = [] := by decide +kernel
theorem w2428_closed_1536_0_1_3_0_2_3 : cutEval 4 w2428_state_1536_0_1_3_0_2_3 = false := by
  rw [← frontier_correct 4 3,w2428_empty_1536_0_1_3_0_2_3]
  rfl
#print axioms w2428_closed_1536_0_1_3_0_2_3
end ShanDenseSearch
