import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_1_2_1_0_1_0_2_0
import Fano2437_4_1_2_1_0_1_0_2_1
import Fano2437_4_1_2_1_0_1_0_2_2
import Fano2437_4_1_2_1_0_1_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_1_0_1_0_2 : CutState := ⟨12,[6176,9217,8720,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[8228]),(false,[]),(false,[336,2128]),(false,[1120,8288])],0,10⟩
theorem w2437_kids_4_1_2_1_0_1_0_2 : frontier 4 1 w2437_state_4_1_2_1_0_1_0_2 = [w2437_state_4_1_2_1_0_1_0_2_0,w2437_state_4_1_2_1_0_1_0_2_1,w2437_state_4_1_2_1_0_1_0_2_2,w2437_state_4_1_2_1_0_1_0_2_3] := by decide +kernel
theorem w2437_closed_4_1_2_1_0_1_0_2 : cutEval 4 w2437_state_4_1_2_1_0_1_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_1_2_1_0_1_0_2]
  simp [w2437_closed_4_1_2_1_0_1_0_2_0,w2437_closed_4_1_2_1_0_1_0_2_1,w2437_closed_4_1_2_1_0_1_0_2_2,w2437_closed_4_1_2_1_0_1_0_2_3]
#print axioms w2437_closed_4_1_2_1_0_1_0_2
end ShanDenseSearch
