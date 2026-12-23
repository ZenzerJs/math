import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_1_2_3_2_0_0
import Fano2437_4_1_2_3_2_0_1
import Fano2437_4_1_2_3_2_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_3_2_0 : CutState := ⟨14,[8705,4612,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(true,[6145,6152,6176]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[578,1090]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[2084]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],2,10⟩
theorem w2437_kids_4_1_2_3_2_0 : frontier 4 1 w2437_state_4_1_2_3_2_0 = [w2437_state_4_1_2_3_2_0_0,w2437_state_4_1_2_3_2_0_1,w2437_state_4_1_2_3_2_0_2] := by decide +kernel
theorem w2437_closed_4_1_2_3_2_0 : cutEval 4 w2437_state_4_1_2_3_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_1_2_3_2_0]
  simp [w2437_closed_4_1_2_3_2_0_0,w2437_closed_4_1_2_3_2_0_1,w2437_closed_4_1_2_3_2_0_2]
#print axioms w2437_closed_4_1_2_3_2_0
end ShanDenseSearch
