import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_2_0_1 : CutState := ⟨13,[6160,9217,8720,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042]),(false,[]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044]),(false,[548]),(false,[]),(false,[208,336,1104]),(false,[])],1,10⟩
theorem w2437_empty_2_0_2_1_2_0_1 : frontier 4 1 w2437_state_2_0_2_1_2_0_1 = [] := by decide +kernel
theorem w2437_closed_2_0_2_1_2_0_1 : cutEval 4 w2437_state_2_0_2_1_2_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_0_2_1_2_0_1]
  rfl
#print axioms w2437_closed_2_0_2_1_2_0_1
end ShanDenseSearch
