import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_0_1_0_1_0_0
import Fano2437_3_0_1_0_1_0_1
import Fano2437_3_0_1_0_1_0_2
import Fano2437_3_0_1_0_1_0_3
import Fano2437_3_0_1_0_1_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_1_0_1_0 : CutState := ⟨14,[8705,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,10⟩
theorem w2437_kids_3_0_1_0_1_0 : frontier 4 1 w2437_state_3_0_1_0_1_0 = [w2437_state_3_0_1_0_1_0_0,w2437_state_3_0_1_0_1_0_1,w2437_state_3_0_1_0_1_0_2,w2437_state_3_0_1_0_1_0_3,w2437_state_3_0_1_0_1_0_4] := by decide +kernel
theorem w2437_closed_3_0_1_0_1_0 : cutEval 4 w2437_state_3_0_1_0_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_0_1_0_1_0]
  simp [w2437_closed_3_0_1_0_1_0_0,w2437_closed_3_0_1_0_1_0_1,w2437_closed_3_0_1_0_1_0_2,w2437_closed_3_0_1_0_1_0_3,w2437_closed_3_0_1_0_1_0_4]
#print axioms w2437_closed_3_0_1_0_1_0
end ShanDenseSearch
