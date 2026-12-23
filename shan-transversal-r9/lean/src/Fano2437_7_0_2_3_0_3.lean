import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_3_0_3 : CutState := ⟨14,[9232,4609,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10272]),(false,[145]),(false,[161,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,4114]),(false,[162,290,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,532,4116]),(false,[164,292,8228]),(false,[196,2116,4164]),(false,[]),(false,[224,352,8288])],2,10⟩
theorem w2437_empty_7_0_2_3_0_3 : frontier 4 1 w2437_state_7_0_2_3_0_3 = [] := by decide +kernel
theorem w2437_closed_7_0_2_3_0_3 : cutEval 4 w2437_state_7_0_2_3_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_0_2_3_0_3]
  rfl
#print axioms w2437_closed_7_0_2_3_0_3
end ShanDenseSearch
