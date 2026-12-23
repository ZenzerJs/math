import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_0_2_3_0
import Fano2436_0_0_2_3_1
import Fano2436_0_0_2_3_2
import Fano2436_0_0_2_3_3
import Fano2436_0_0_2_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_3 : CutState := ⟨15,[1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],3,11⟩
theorem w2436_frontier_0_0_2_3 : frontier 4 1 w2436_state_0_0_2_3 = [w2436_state_0_0_2_3_0, w2436_state_0_0_2_3_1, w2436_state_0_0_2_3_2, w2436_state_0_0_2_3_3, w2436_state_0_0_2_3_4] := by decide +kernel
theorem w2436_closed_0_0_2_3 : cutEval 4 w2436_state_0_0_2_3 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_2_3]
  simp [w2436_closed_0_0_2_3_0, w2436_closed_0_0_2_3_1, w2436_closed_0_0_2_3_2, w2436_closed_0_0_2_3_3, w2436_closed_0_0_2_3_4]
#print axioms w2436_closed_0_0_2_3
end ShanDenseSearch
