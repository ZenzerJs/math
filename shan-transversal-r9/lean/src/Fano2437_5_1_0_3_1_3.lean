import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_0_3_1_3_0
import Fano2437_5_1_0_3_1_3_1
import Fano2437_5_1_0_3_1_3_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_0_3_1_3 : CutState := ⟨14,[9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10248]),(false,[145,1041,4113]),(false,[161,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,10⟩
theorem w2437_kids_5_1_0_3_1_3 : frontier 4 1 w2437_state_5_1_0_3_1_3 = [w2437_state_5_1_0_3_1_3_0,w2437_state_5_1_0_3_1_3_1,w2437_state_5_1_0_3_1_3_2] := by decide +kernel
theorem w2437_closed_5_1_0_3_1_3 : cutEval 4 w2437_state_5_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_0_3_1_3]
  simp [w2437_closed_5_1_0_3_1_3_0,w2437_closed_5_1_0_3_1_3_1,w2437_closed_5_1_0_3_1_3_2]
#print axioms w2437_closed_5_1_0_3_1_3
end ShanDenseSearch
