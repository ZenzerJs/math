import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_2_2_2_0
import Fano2437_1_0_2_2_2_1
import Fano2437_1_0_2_2_2_2
import Fano2437_1_0_2_2_2_3
import Fano2437_1_0_2_2_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_2_2 : CutState := ⟨15,[8708,2568,1552,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,1060,4132]),(false,[196,324,2116,4164]),(false,[2128,4176]),(false,[608,4192])],3,10⟩
theorem w2437_kids_1_0_2_2_2 : frontier 4 1 w2437_state_1_0_2_2_2 = [w2437_state_1_0_2_2_2_0,w2437_state_1_0_2_2_2_1,w2437_state_1_0_2_2_2_2,w2437_state_1_0_2_2_2_3,w2437_state_1_0_2_2_2_4] := by decide +kernel
theorem w2437_closed_1_0_2_2_2 : cutEval 4 w2437_state_1_0_2_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_2_2_2]
  simp [w2437_closed_1_0_2_2_2_0,w2437_closed_1_0_2_2_2_1,w2437_closed_1_0_2_2_2_2,w2437_closed_1_0_2_2_2_3,w2437_closed_1_0_2_2_2_4]
#print axioms w2437_closed_1_0_2_2_2
end ShanDenseSearch
