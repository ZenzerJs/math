import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_2_3_0_1_0 : CutState := ⟨12,[10242,6176,9217,8720,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[546,1058]),(false,[194,322]),(false,[140,1036,4108]),(false,[276,2068]),(false,[8228]),(false,[324,8260]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_empty_5_0_2_2_3_0_1_0 : frontier 4 5 w2437_state_5_0_2_2_3_0_1_0 = [] := by decide +kernel
theorem w2437_closed_5_0_2_2_3_0_1_0 : cutEval 4 w2437_state_5_0_2_2_3_0_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_5_0_2_2_3_0_1_0]
  rfl
#print axioms w2437_closed_5_0_2_2_3_0_1_0
end ShanDenseSearch
