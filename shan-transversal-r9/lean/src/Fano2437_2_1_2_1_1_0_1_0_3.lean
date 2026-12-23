import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_0_1_0_3 : CutState := ⟨11,[4113,10256,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148]),(false,[2084]),(false,[]),(false,[208,336]),(false,[2144])],0,9⟩
theorem w2437_empty_2_1_2_1_1_0_1_0_3 : frontier 4 3 w2437_state_2_1_2_1_1_0_1_0_3 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_0_1_0_3 : cutEval 4 w2437_state_2_1_2_1_1_0_1_0_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_2_1_2_1_1_0_1_0_3]
  rfl
#print axioms w2437_closed_2_1_2_1_1_0_1_0_3
end ShanDenseSearch
