import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3_2_0_0_0 : CutState := ⟨12,[10242,6152,9217,8708,2592,1544,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266]),(false,[530]),(false,[1058]),(false,[]),(false,[140,268]),(false,[2068]),(false,[292]),(false,[324]),(false,[592,4176]),(false,[224,4192])],0,10⟩
theorem w2437_empty_1_0_1_3_2_0_0_0 : frontier 4 3 w2437_state_1_0_1_3_2_0_0_0 = [] := by decide +kernel
theorem w2437_closed_1_0_1_3_2_0_0_0 : cutEval 4 w2437_state_1_0_1_3_2_0_0_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_0_1_3_2_0_0_0]
  rfl
#print axioms w2437_closed_1_0_1_3_2_0_0_0
end ShanDenseSearch
