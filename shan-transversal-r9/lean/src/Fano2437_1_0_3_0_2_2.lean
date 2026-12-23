import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_3_0_2_2_0
import Fano2437_1_0_3_0_2_2_1
import Fano2437_1_0_3_0_2_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_0_2_2 : CutState := ⟨14,[9220,8712,2562,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106]),(false,[146,1042,8210]),(false,[162,290,8226]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[532,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[8288])],2,10⟩
theorem w2437_kids_1_0_3_0_2_2 : frontier 4 1 w2437_state_1_0_3_0_2_2 = [w2437_state_1_0_3_0_2_2_0,w2437_state_1_0_3_0_2_2_1,w2437_state_1_0_3_0_2_2_2] := by decide +kernel
theorem w2437_closed_1_0_3_0_2_2 : cutEval 4 w2437_state_1_0_3_0_2_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_3_0_2_2]
  simp [w2437_closed_1_0_3_0_2_2_0,w2437_closed_1_0_3_0_2_2_1,w2437_closed_1_0_3_0_2_2_2]
#print axioms w2437_closed_1_0_3_0_2_2
end ShanDenseSearch
