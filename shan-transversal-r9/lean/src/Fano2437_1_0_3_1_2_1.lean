import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_3_1_2_1_0
import Fano2437_1_0_3_1_2_1_1
import Fano2437_1_0_3_1_2_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_1_2_1 : CutState := ⟨14,[9218,8712,2564,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,2058,4106]),(false,[530,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,1044,8212]),(false,[164,292,8228]),(false,[324,8260]),(false,[592,1104,8272]),(false,[8288])],2,10⟩
theorem w2437_kids_1_0_3_1_2_1 : frontier 4 1 w2437_state_1_0_3_1_2_1 = [w2437_state_1_0_3_1_2_1_0,w2437_state_1_0_3_1_2_1_1,w2437_state_1_0_3_1_2_1_2] := by decide +kernel
theorem w2437_closed_1_0_3_1_2_1 : cutEval 4 w2437_state_1_0_3_1_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_3_1_2_1]
  simp [w2437_closed_1_0_3_1_2_1_0,w2437_closed_1_0_3_1_2_1_1,w2437_closed_1_0_3_1_2_1_2]
#print axioms w2437_closed_1_0_3_1_2_1
end ShanDenseSearch
