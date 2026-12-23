import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_3_1_0_1 : CutState := ⟨13,[6176,9217,4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,545]),(false,[138,1034,2058]),(false,[146,274]),(false,[]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[548]),(false,[]),(false,[336]),(false,[])],1,10⟩
theorem w2437_empty_6_0_2_3_1_0_1 : frontier 4 1 w2437_state_6_0_2_3_1_0_1 = [] := by decide +kernel
theorem w2437_closed_6_0_2_3_1_0_1 : cutEval 4 w2437_state_6_0_2_3_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_6_0_2_3_1_0_1]
  rfl
#print axioms w2437_closed_6_0_2_3_1_0_1
end ShanDenseSearch
