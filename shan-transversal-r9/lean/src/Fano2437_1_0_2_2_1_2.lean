import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_2_2_1_2_0
import Fano2437_1_0_2_2_1_2_1
import Fano2437_1_0_2_2_1_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_2_1_2 : CutState := ⟨14,[9224,8706,2568,1552,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,2066,4114]),(false,[162,1058,4130]),(false,[194,322,2114,4162]),(false,[140,268,4108]),(false,[8212]),(false,[548,1060,8228]),(false,[8260]),(false,[]),(false,[608])],2,10⟩
theorem w2437_kids_1_0_2_2_1_2 : frontier 4 1 w2437_state_1_0_2_2_1_2 = [w2437_state_1_0_2_2_1_2_0,w2437_state_1_0_2_2_1_2_1,w2437_state_1_0_2_2_1_2_2] := by decide +kernel
theorem w2437_closed_1_0_2_2_1_2 : cutEval 4 w2437_state_1_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_2_2_1_2]
  simp [w2437_closed_1_0_2_2_1_2_0,w2437_closed_1_0_2_2_1_2_1,w2437_closed_1_0_2_2_1_2_2]
#print axioms w2437_closed_1_0_2_2_1_2
end ShanDenseSearch
