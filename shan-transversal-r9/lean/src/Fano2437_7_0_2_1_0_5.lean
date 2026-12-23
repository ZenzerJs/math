import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_5 : CutState := ⟨14,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
theorem w2437_empty_7_0_2_1_0_5 : frontier 4 1 w2437_state_7_0_2_1_0_5 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_5 : cutEval 4 w2437_state_7_0_2_1_0_5 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_0_2_1_0_5]
  rfl
#print axioms w2437_closed_7_0_2_1_0_5
end ShanDenseSearch
