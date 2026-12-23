import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_2_3_1 : CutState := ⟨14,[9218,8720,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,4106]),(false,[146,274,2066,4114]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044]),(false,[548,1060,8228]),(false,[324,8260]),(false,[2128]),(false,[])],2,10⟩
theorem w2437_empty_5_0_2_2_3_1 : frontier 4 3 w2437_state_5_0_2_2_3_1 = [] := by decide +kernel
theorem w2437_closed_5_0_2_2_3_1 : cutEval 4 w2437_state_5_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_2_2_3_1]
  rfl
#print axioms w2437_closed_5_0_2_2_3_1
end ShanDenseSearch
