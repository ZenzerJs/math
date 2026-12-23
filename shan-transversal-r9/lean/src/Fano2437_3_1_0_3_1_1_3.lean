import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_1_0_3_1_1_3_0
import Fano2437_3_1_0_3_1_1_3_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_3_1_1_3 : CutState := ⟨13,[9248,8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[1041,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[1104]),(false,[608,2144,4192])],1,10⟩
theorem w2437_kids_3_1_0_3_1_1_3 : frontier 4 1 w2437_state_3_1_0_3_1_1_3 = [w2437_state_3_1_0_3_1_1_3_0,w2437_state_3_1_0_3_1_1_3_1] := by decide +kernel
theorem w2437_closed_3_1_0_3_1_1_3 : cutEval 4 w2437_state_3_1_0_3_1_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_1_0_3_1_1_3]
  simp [w2437_closed_3_1_0_3_1_1_3_0,w2437_closed_3_1_0_3_1_1_3_1]
#print axioms w2437_closed_3_1_0_3_1_1_3
end ShanDenseSearch
