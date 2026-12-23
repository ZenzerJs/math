import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_0_0_2_0_3 : CutState := ⟨12,[9217,8736,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[162,290,1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[224,352,1120,2144])],1,10⟩
theorem w2437_empty_4_0_3_0_0_2_0_3 : frontier 4 1 w2437_state_4_0_3_0_0_2_0_3 = [] := by decide +kernel
theorem w2437_closed_4_0_3_0_0_2_0_3 : cutEval 4 w2437_state_4_0_3_0_0_2_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_3_0_0_2_0_3]
  rfl
#print axioms w2437_closed_4_0_3_0_0_2_0_3
end ShanDenseSearch
