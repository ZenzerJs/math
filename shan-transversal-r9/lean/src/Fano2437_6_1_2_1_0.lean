import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_1_2_1_0_0
import Fano2437_6_1_2_1_0_1
import Fano2437_6_1_2_1_0_2
import Fano2437_6_1_2_1_0_3
import Fano2437_6_1_2_1_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_1_0 : CutState := ⟨15,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_kids_6_1_2_1_0 : frontier 4 1 w2437_state_6_1_2_1_0 = [w2437_state_6_1_2_1_0_0,w2437_state_6_1_2_1_0_1,w2437_state_6_1_2_1_0_2,w2437_state_6_1_2_1_0_3,w2437_state_6_1_2_1_0_4] := by decide +kernel
theorem w2437_closed_6_1_2_1_0 : cutEval 4 w2437_state_6_1_2_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_1_2_1_0]
  simp [w2437_closed_6_1_2_1_0_0,w2437_closed_6_1_2_1_0_1,w2437_closed_6_1_2_1_0_2,w2437_closed_6_1_2_1_0_3,w2437_closed_6_1_2_1_0_4]
#print axioms w2437_closed_6_1_2_1_0
end ShanDenseSearch
