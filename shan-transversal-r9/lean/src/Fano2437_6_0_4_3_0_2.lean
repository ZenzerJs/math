import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_4_3_0_2_0
import Fano2437_6_0_4_3_0_2_1
import Fano2437_6_0_4_3_0_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_2 : CutState := ⟨14,[9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276]),(false,[548,2084]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_kids_6_0_4_3_0_2 : frontier 4 1 w2437_state_6_0_4_3_0_2 = [w2437_state_6_0_4_3_0_2_0,w2437_state_6_0_4_3_0_2_1,w2437_state_6_0_4_3_0_2_2] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_2 : cutEval 4 w2437_state_6_0_4_3_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_4_3_0_2]
  simp [w2437_closed_6_0_4_3_0_2_0,w2437_closed_6_0_4_3_0_2_1,w2437_closed_6_0_4_3_0_2_2]
#print axioms w2437_closed_6_0_4_3_0_2
end ShanDenseSearch
