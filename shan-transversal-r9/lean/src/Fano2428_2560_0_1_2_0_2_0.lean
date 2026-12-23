import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_2_0_2_0 : CutState := ⟨17,[9217,8736,4609,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[6152,6160]),(true,[10242,10244,10256]),(false,[137]),(false,[145]),(false,[161]),(false,[193]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,2082,4130]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[196]),(false,[584,1096]),(false,[8272]),(false,[1120])],2,10⟩
theorem w2428_empty_2560_0_1_2_0_2_0 : frontier 4 3 w2428_state_2560_0_1_2_0_2_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_2_0_2_0 : cutEval 4 w2428_state_2560_0_1_2_0_2_0 = false := by
  rw [← frontier_correct 4 3,w2428_empty_2560_0_1_2_0_2_0]
  rfl
#print axioms w2428_closed_2560_0_1_2_0_2_0
end ShanDenseSearch
