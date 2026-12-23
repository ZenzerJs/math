import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_3 : CutState := ⟨14,[9232,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,1058,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,1060,8228]),(false,[196,2116,4164]),(false,[208]),(false,[224,1120,8288])],2,10⟩
theorem w2437_empty_7_0_2_1_0_3 : frontier 4 3 w2437_state_7_0_2_1_0_3 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_3 : cutEval 4 w2437_state_7_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_1_0_3]
  rfl
#print axioms w2437_closed_7_0_2_1_0_3
end ShanDenseSearch
