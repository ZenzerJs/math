import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_0_2_3_0_0 : CutState := ⟨11,[145,10242,6176,8720,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,1034,4106]),(false,[274,4114]),(false,[546,1058]),(false,[194,4162]),(false,[140,1036,4108]),(false,[276,2068]),(false,[]),(false,[2116]),(false,[2128]),(false,[])],0,9⟩
theorem w2437_empty_0_0_2_2_0_2_3_0_0 : frontier 4 3 w2437_state_0_0_2_2_0_2_3_0_0 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_0_2_3_0_0 : cutEval 4 w2437_state_0_0_2_2_0_2_3_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_0_2_2_0_2_3_0_0]
  rfl
#print axioms w2437_closed_0_0_2_2_0_2_3_0_0
end ShanDenseSearch
