import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_1_1_1_2_0_0
import Fano2437_1_1_1_1_2_0_1
import Fano2437_1_1_1_1_2_0_2
import Fano2437_1_1_1_1_2_0_3
import Fano2437_1_1_1_1_2_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_1_2_0 : CutState := ⟨14,[9217,8720,2564,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(true,[10248,10272]),(false,[145,273,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,4106,8202]),(false,[4114]),(false,[546]),(false,[578]),(false,[140,268,4108,8204]),(false,[148,276,4116]),(false,[8228]),(false,[324,8260]),(false,[208,1104,4176]),(false,[608,1120,8288])],2,10⟩
theorem w2437_kids_1_1_1_1_2_0 : frontier 4 1 w2437_state_1_1_1_1_2_0 = [w2437_state_1_1_1_1_2_0_0,w2437_state_1_1_1_1_2_0_1,w2437_state_1_1_1_1_2_0_2,w2437_state_1_1_1_1_2_0_3,w2437_state_1_1_1_1_2_0_4] := by decide +kernel
theorem w2437_closed_1_1_1_1_2_0 : cutEval 4 w2437_state_1_1_1_1_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_1_1_1_2_0]
  simp [w2437_closed_1_1_1_1_2_0_0,w2437_closed_1_1_1_1_2_0_1,w2437_closed_1_1_1_1_2_0_2,w2437_closed_1_1_1_1_2_0_3,w2437_closed_1_1_1_1_2_0_4]
#print axioms w2437_closed_1_1_1_1_2_0
end ShanDenseSearch
