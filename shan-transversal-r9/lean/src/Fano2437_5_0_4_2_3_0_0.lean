import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_2_3_0_0 : CutState := ⟨13,[6160,9217,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548]),(false,[196,324,8260]),(false,[]),(false,[608])],1,10⟩
theorem w2437_empty_5_0_4_2_3_0_0 : frontier 4 3 w2437_state_5_0_4_2_3_0_0 = [] := by decide +kernel
theorem w2437_closed_5_0_4_2_3_0_0 : cutEval 4 w2437_state_5_0_4_2_3_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_4_2_3_0_0]
  rfl
#print axioms w2437_closed_5_0_4_2_3_0_0
end ShanDenseSearch
