import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_4_3_0_0_1 : CutState := ⟨12,[10244,6152,9217,8720,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034]),(false,[2066]),(false,[8226]),(false,[322,8258]),(false,[140,524,1036]),(false,[4116]),(false,[1060]),(false,[196,324]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_empty_5_0_2_4_3_0_0_1 : frontier 4 4 w2437_state_5_0_2_4_3_0_0_1 = [] := by decide +kernel
theorem w2437_closed_5_0_2_4_3_0_0_1 : cutEval 4 w2437_state_5_0_2_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_2_4_3_0_0_1]
  rfl
#print axioms w2437_closed_5_0_2_4_3_0_0_1
end ShanDenseSearch
