import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_1_1_2_2_0_0
import Fano2437_1_1_1_2_2_0_1
import Fano2437_1_1_1_2_2_0_2
import Fano2437_1_1_1_2_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_2_2_0 : CutState := ⟨14,[9217,8708,2576,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6176]),(true,[10248,10272]),(false,[145,273,4113]),(false,[161,289,545,2081,4129]),(false,[138,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324]),(false,[208,1104,4176,8272]),(false,[608,4192])],2,10⟩
theorem w2437_kids_1_1_1_2_2_0 : frontier 4 1 w2437_state_1_1_1_2_2_0 = [w2437_state_1_1_1_2_2_0_0,w2437_state_1_1_1_2_2_0_1,w2437_state_1_1_1_2_2_0_2,w2437_state_1_1_1_2_2_0_3] := by decide +kernel
theorem w2437_closed_1_1_1_2_2_0 : cutEval 4 w2437_state_1_1_1_2_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_1_1_2_2_0]
  simp [w2437_closed_1_1_1_2_2_0_0,w2437_closed_1_1_1_2_2_0_1,w2437_closed_1_1_1_2_2_0_2,w2437_closed_1_1_1_2_2_0_3]
#print axioms w2437_closed_1_1_1_2_2_0
end ShanDenseSearch
