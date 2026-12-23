import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_4_1_0_2_0_0
import Fano2437_4_0_4_1_0_2_0_1
import Fano2437_4_0_4_1_0_2_0_2
import Fano2437_4_0_4_1_0_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_1_0_2_0 : CutState := ⟨13,[9217,8720,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[196]),(false,[208,336,1104,2128]),(false,[608,1120])],1,10⟩
theorem w2437_kids_4_0_4_1_0_2_0 : frontier 4 1 w2437_state_4_0_4_1_0_2_0 = [w2437_state_4_0_4_1_0_2_0_0,w2437_state_4_0_4_1_0_2_0_1,w2437_state_4_0_4_1_0_2_0_2,w2437_state_4_0_4_1_0_2_0_3] := by decide +kernel
theorem w2437_closed_4_0_4_1_0_2_0 : cutEval 4 w2437_state_4_0_4_1_0_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_4_1_0_2_0]
  simp [w2437_closed_4_0_4_1_0_2_0_0,w2437_closed_4_0_4_1_0_2_0_1,w2437_closed_4_0_4_1_0_2_0_2,w2437_closed_4_0_4_1_0_2_0_3]
#print axioms w2437_closed_4_0_4_1_0_2_0
end ShanDenseSearch
