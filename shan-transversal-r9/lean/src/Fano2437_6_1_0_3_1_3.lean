import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_3_1_3 : CutState := ⟨14,[9232,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145]),(true,[10244,10248,10272]),(false,[145,4113]),(false,[545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,4114]),(false,[546]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116]),(false,[]),(false,[324,2116,8260]),(false,[208,4176]),(false,[608])],2,10⟩
theorem w2437_empty_6_1_0_3_1_3 : frontier 4 3 w2437_state_6_1_0_3_1_3 = [] := by decide +kernel
theorem w2437_closed_6_1_0_3_1_3 : cutEval 4 w2437_state_6_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_6_1_0_3_1_3]
  rfl
#print axioms w2437_closed_6_1_0_3_1_3
end ShanDenseSearch
