import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_0_1_3_0
import Fano2436_0_0_1_3_1
import Fano2436_0_0_1_3_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_1_3 : CutState := ⟨15,[1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232]),(true,[6148,6152,6176]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],3,11⟩
theorem w2436_frontier_0_0_1_3 : frontier 4 1 w2436_state_0_0_1_3 = [w2436_state_0_0_1_3_0, w2436_state_0_0_1_3_1, w2436_state_0_0_1_3_2] := by decide +kernel
theorem w2436_closed_0_0_1_3 : cutEval 4 w2436_state_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_1_3]
  simp [w2436_closed_0_0_1_3_0, w2436_closed_0_0_1_3_1, w2436_closed_0_0_1_3_2]
#print axioms w2436_closed_0_0_1_3
end ShanDenseSearch
