import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_0_0_0 : CutState := ⟨17,[9217,8706,4609,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[137]),(false,[145]),(false,[161]),(false,[]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,10⟩
theorem w2428_empty_2560_0_1_1_0_0_0 : frontier 4 3 w2428_state_2560_0_1_1_0_0_0 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_0_0_0 : cutEval 4 w2428_state_2560_0_1_1_0_0_0 = false := by
  rw [← frontier_correct 4 3,w2428_empty_2560_0_1_1_0_0_0]
  rfl
#print axioms w2428_closed_2560_0_1_1_0_0_0
end ShanDenseSearch
