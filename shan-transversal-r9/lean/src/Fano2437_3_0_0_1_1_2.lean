import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_3_0_0_1_1_2_0
import Fano2437_3_0_0_1_1_2_1
import Fano2437_3_0_0_1_1_2_2
import Fano2437_3_0_0_1_1_2_3
import Fano2437_3_0_0_1_1_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_0_0_1_1_2 : CutState := ⟨14,[8736,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,10⟩
theorem w2437_kids_3_0_0_1_1_2 : frontier 4 1 w2437_state_3_0_0_1_1_2 = [w2437_state_3_0_0_1_1_2_0,w2437_state_3_0_0_1_1_2_1,w2437_state_3_0_0_1_1_2_2,w2437_state_3_0_0_1_1_2_3,w2437_state_3_0_0_1_1_2_4] := by decide +kernel
theorem w2437_closed_3_0_0_1_1_2 : cutEval 4 w2437_state_3_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_3_0_0_1_1_2]
  simp [w2437_closed_3_0_0_1_1_2_0,w2437_closed_3_0_0_1_1_2_1,w2437_closed_3_0_0_1_1_2_2,w2437_closed_3_0_0_1_1_2_3,w2437_closed_3_0_0_1_1_2_4]
#print axioms w2437_closed_3_0_0_1_1_2
end ShanDenseSearch
