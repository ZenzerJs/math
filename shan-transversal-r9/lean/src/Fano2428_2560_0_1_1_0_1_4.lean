import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_1_0_1_4 : CutState := ⟨17,[8708,4609,1544,8456,2305,7,56,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[137]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[1089,8257]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[200,2120,4168]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
theorem w2428_empty_2560_0_1_1_0_1_4 : frontier 4 1 w2428_state_2560_0_1_1_0_1_4 = [] := by decide +kernel
theorem w2428_closed_2560_0_1_1_0_1_4 : cutEval 4 w2428_state_2560_0_1_1_0_1_4 = false := by
  rw [← frontier_correct 4 1,w2428_empty_2560_0_1_1_0_1_4]
  rfl
#print axioms w2428_closed_2560_0_1_1_0_1_4
end ShanDenseSearch
