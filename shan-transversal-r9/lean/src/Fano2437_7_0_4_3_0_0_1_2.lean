import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_3_0_0_1_2 : CutState := ⟨12,[10248,6160,9217,4609,1568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,266,522,1034,4106]),(false,[146,1042,8210]),(false,[162,2082,4130]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[148,1044,8212]),(false,[164,2084,4132]),(false,[196]),(false,[8272]),(false,[2144])],0,10⟩
theorem w2437_empty_7_0_4_3_0_0_1_2 : frontier 4 5 w2437_state_7_0_4_3_0_0_1_2 = [] := by decide +kernel
theorem w2437_closed_7_0_4_3_0_0_1_2 : cutEval 4 w2437_state_7_0_4_3_0_0_1_2 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_4_3_0_0_1_2]
  rfl
#print axioms w2437_closed_7_0_4_3_0_0_1_2
end ShanDenseSearch
