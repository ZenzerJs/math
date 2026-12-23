import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_0_3_1_0
import Fano2437_3_1_0_3_1_1
import Fano2437_3_1_0_3_1_2
import Fano2437_3_1_0_3_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_3_1 : CutState := ⟨15,[4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],3,10⟩
theorem w2437_kids_3_1_0_3_1 : frontier 4 1 w2437_state_3_1_0_3_1 = [w2437_state_3_1_0_3_1_0,w2437_state_3_1_0_3_1_1,w2437_state_3_1_0_3_1_2,w2437_state_3_1_0_3_1_3] := by decide +kernel
theorem w2437_closed_3_1_0_3_1 : cutEval 4 w2437_state_3_1_0_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_0_3_1]
  simp [w2437_closed_3_1_0_3_1_0,w2437_closed_3_1_0_3_1_1,w2437_closed_3_1_0_3_1_2,w2437_closed_3_1_0_3_1_3]
#print axioms w2437_closed_3_1_0_3_1
end ShanDenseSearch
