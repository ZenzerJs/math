import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_1_1_2_0
import Fano2437_2_0_1_1_2_1
import Fano2437_2_0_1_1_2_2
import Fano2437_2_0_1_1_2_3
import Fano2437_2_0_1_1_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_1_1_2 : CutState := ⟨15,[8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],3,10⟩
theorem w2437_kids_2_0_1_1_2 : frontier 4 1 w2437_state_2_0_1_1_2 = [w2437_state_2_0_1_1_2_0,w2437_state_2_0_1_1_2_1,w2437_state_2_0_1_1_2_2,w2437_state_2_0_1_1_2_3,w2437_state_2_0_1_1_2_4] := by decide +kernel
theorem w2437_closed_2_0_1_1_2 : cutEval 4 w2437_state_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_1_1_2]
  simp [w2437_closed_2_0_1_1_2_0,w2437_closed_2_0_1_1_2_1,w2437_closed_2_0_1_1_2_2,w2437_closed_2_0_1_1_2_3,w2437_closed_2_0_1_1_2_4]
#print axioms w2437_closed_2_0_1_1_2
end ShanDenseSearch
