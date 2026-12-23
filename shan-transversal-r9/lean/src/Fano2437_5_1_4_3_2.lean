import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_4_3_2_0
import Fano2437_5_1_4_3_2_1
import Fano2437_5_1_4_3_2_2
import Fano2437_5_1_4_3_2_3
import Fano2437_5_1_4_3_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_4_3_2 : CutState := ⟨15,[8708,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10248]),(false,[145,273,1041,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],3,10⟩
theorem w2437_kids_5_1_4_3_2 : frontier 4 1 w2437_state_5_1_4_3_2 = [w2437_state_5_1_4_3_2_0,w2437_state_5_1_4_3_2_1,w2437_state_5_1_4_3_2_2,w2437_state_5_1_4_3_2_3,w2437_state_5_1_4_3_2_4] := by decide +kernel
theorem w2437_closed_5_1_4_3_2 : cutEval 4 w2437_state_5_1_4_3_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_4_3_2]
  simp [w2437_closed_5_1_4_3_2_0,w2437_closed_5_1_4_3_2_1,w2437_closed_5_1_4_3_2_2,w2437_closed_5_1_4_3_2_3,w2437_closed_5_1_4_3_2_4]
#print axioms w2437_closed_5_1_4_3_2
end ShanDenseSearch
