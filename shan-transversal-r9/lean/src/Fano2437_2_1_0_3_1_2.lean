import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_0_3_1_2 : CutState := ⟨14,[9248,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[530,1042]),(false,[]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104]),(false,[224,352,2144])],2,10⟩
theorem w2437_empty_2_1_0_3_1_2 : frontier 4 2 w2437_state_2_1_0_3_1_2 = [] := by decide +kernel
theorem w2437_closed_2_1_0_3_1_2 : cutEval 4 w2437_state_2_1_0_3_1_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_1_0_3_1_2]
  rfl
#print axioms w2437_closed_2_1_0_3_1_2
end ShanDenseSearch
