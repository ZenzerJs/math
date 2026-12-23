import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_3_0_0_2 : CutState := ⟨14,[9224,8706,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532,1044]),(false,[1060,8228]),(false,[]),(false,[208,592,1104]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_2_0_3_0_0_2 : frontier 4 6 w2437_state_2_0_3_0_0_2 = [] := by decide +kernel
theorem w2437_closed_2_0_3_0_0_2 : cutEval 4 w2437_state_2_0_3_0_0_2 = false := by
  rw [← frontier_correct 4 6,w2437_empty_2_0_3_0_0_2]
  rfl
#print axioms w2437_closed_2_0_3_0_0_2
end ShanDenseSearch
