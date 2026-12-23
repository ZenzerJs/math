import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_0_4_3_0
import Fano2436_0_0_4_3_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_4_3 : CutState := ⟨15,[1568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,8210]),(false,[162,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,2144,4192])],3,11⟩
theorem w2436_frontier_0_0_4_3 : frontier 4 1 w2436_state_0_0_4_3 = [w2436_state_0_0_4_3_0, w2436_state_0_0_4_3_1] := by decide +kernel
theorem w2436_closed_0_0_4_3 : cutEval 4 w2436_state_0_0_4_3 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_4_3]
  simp [w2436_closed_0_0_4_3_0, w2436_closed_0_0_4_3_1]
#print axioms w2436_closed_0_0_4_3
end ShanDenseSearch
