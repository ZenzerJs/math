import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_2_2_1 : CutState := ⟨12,[10244,6176,8720,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,1034]),(false,[274,2066]),(false,[8226]),(false,[322,2114,8258]),(false,[140,1036,4108]),(false,[148,4116]),(false,[548,1060]),(false,[4164]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_empty_0_0_2_2_1_2_2_1 : frontier 4 4 w2437_state_0_0_2_2_1_2_2_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_2_2_1 : cutEval 4 w2437_state_0_0_2_2_1_2_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_0_2_2_1_2_2_1]
  rfl
#print axioms w2437_closed_0_0_2_2_1_2_2_1
end ShanDenseSearch
