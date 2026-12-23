import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_3_0_0_1 : CutState := ⟨13,[6176,9217,4609,1568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,4114]),(false,[162,290,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,4116]),(false,[164,292,8228]),(false,[196]),(false,[208,592,4176]),(false,[224,352,8288])],1,10⟩
theorem w2437_empty_7_0_3_3_0_0_1 : frontier 4 5 w2437_state_7_0_3_3_0_0_1 = [] := by decide +kernel
theorem w2437_closed_7_0_3_3_0_0_1 : cutEval 4 w2437_state_7_0_3_3_0_0_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_3_3_0_0_1]
  rfl
#print axioms w2437_closed_7_0_3_3_0_0_1
end ShanDenseSearch
