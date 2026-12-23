import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_0_1_0_0_0 : CutState := ⟨12,[10256,6152,9217,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[530,1042]),(false,[8226]),(false,[578,1090]),(false,[140,1036]),(false,[148,276,4116]),(false,[292,2084]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem w2437_empty_2_1_2_0_1_0_0_0 : frontier 4 5 w2437_state_2_1_2_0_1_0_0_0 = [] := by decide +kernel
theorem w2437_closed_2_1_2_0_1_0_0_0 : cutEval 4 w2437_state_2_1_2_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_2_1_2_0_1_0_0_0]
  rfl
#print axioms w2437_closed_2_1_2_0_1_0_0_0
end ShanDenseSearch
