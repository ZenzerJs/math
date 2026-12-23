import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_1_1_3_2_0
import Fano2437_2_0_1_1_3_2_1
import Fano2437_2_0_1_1_3_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_1_1_3_2 : CutState := ⟨14,[9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120])],2,10⟩
theorem w2437_kids_2_0_1_1_3_2 : frontier 4 1 w2437_state_2_0_1_1_3_2 = [w2437_state_2_0_1_1_3_2_0,w2437_state_2_0_1_1_3_2_1,w2437_state_2_0_1_1_3_2_2] := by decide +kernel
theorem w2437_closed_2_0_1_1_3_2 : cutEval 4 w2437_state_2_0_1_1_3_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_1_1_3_2]
  simp [w2437_closed_2_0_1_1_3_2_0,w2437_closed_2_0_1_1_3_2_1,w2437_closed_2_0_1_1_3_2_2]
#print axioms w2437_closed_2_0_1_1_3_2
end ShanDenseSearch
