import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_2_1 : CutState := ⟨13,[6160,8720,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042]),(false,[]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,1044]),(false,[548]),(false,[2116,4164]),(false,[]),(false,[])],1,10⟩
theorem w2437_empty_0_0_2_2_1_2_1 : frontier 4 1 w2437_state_0_0_2_2_1_2_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_2_1 : cutEval 4 w2437_state_0_0_2_2_1_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_0_0_2_2_1_2_1]
  rfl
#print axioms w2437_closed_0_0_2_2_1_2_1
end ShanDenseSearch
