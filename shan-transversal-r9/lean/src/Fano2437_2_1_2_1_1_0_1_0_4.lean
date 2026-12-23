import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_0_1_0_4 : CutState := ⟨11,[10256,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,1036]),(false,[148,4116]),(false,[2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_empty_2_1_2_1_1_0_1_0_4 : frontier 4 2 w2437_state_2_1_2_1_1_0_1_0_4 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_0_1_0_4 : cutEval 4 w2437_state_2_1_2_1_1_0_1_0_4 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_1_2_1_1_0_1_0_4]
  rfl
#print axioms w2437_closed_2_1_2_1_1_0_1_0_4
end ShanDenseSearch
