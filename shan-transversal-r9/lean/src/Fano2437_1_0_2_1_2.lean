import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_2_1_2_0
import Fano2437_1_0_2_1_2_1
import Fano2437_1_0_2_1_2_2
import Fano2437_1_0_2_1_2_3
import Fano2437_1_0_2_1_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_1_2 : CutState := ⟨15,[8712,2564,1552,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[546,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,4116,8212]),(false,[164,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[8272]),(false,[608,1120,8288])],3,10⟩
theorem w2437_kids_1_0_2_1_2 : frontier 4 1 w2437_state_1_0_2_1_2 = [w2437_state_1_0_2_1_2_0,w2437_state_1_0_2_1_2_1,w2437_state_1_0_2_1_2_2,w2437_state_1_0_2_1_2_3,w2437_state_1_0_2_1_2_4] := by decide +kernel
theorem w2437_closed_1_0_2_1_2 : cutEval 4 w2437_state_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_2_1_2]
  simp [w2437_closed_1_0_2_1_2_0,w2437_closed_1_0_2_1_2_1,w2437_closed_1_0_2_1_2_2,w2437_closed_1_0_2_1_2_3,w2437_closed_1_0_2_1_2_4]
#print axioms w2437_closed_1_0_2_1_2
end ShanDenseSearch
