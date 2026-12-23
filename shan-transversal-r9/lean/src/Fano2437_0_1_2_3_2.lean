import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_1_2_3_2_0
import Fano2437_0_1_2_3_2_1
import Fano2437_0_1_2_3_2_2
import Fano2437_0_1_2_3_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_3_2 : CutState := ⟨15,[4612,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[6145,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],3,10⟩
theorem w2437_kids_0_1_2_3_2 : frontier 4 1 w2437_state_0_1_2_3_2 = [w2437_state_0_1_2_3_2_0,w2437_state_0_1_2_3_2_1,w2437_state_0_1_2_3_2_2,w2437_state_0_1_2_3_2_3] := by decide +kernel
theorem w2437_closed_0_1_2_3_2 : cutEval 4 w2437_state_0_1_2_3_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_1_2_3_2]
  simp [w2437_closed_0_1_2_3_2_0,w2437_closed_0_1_2_3_2_1,w2437_closed_0_1_2_3_2_2,w2437_closed_0_1_2_3_2_3]
#print axioms w2437_closed_0_1_2_3_2
end ShanDenseSearch
