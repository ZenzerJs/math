import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_0_3_1_4_0_1 : CutState := ⟨12,[10248,6145,9248,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1041]),(false,[161,545]),(false,[138,1034]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194]),(false,[140,268,1036]),(false,[276,8212]),(false,[2084,4132]),(false,[324,2116]),(false,[]),(false,[2144])],0,10⟩
theorem w2437_empty_6_1_0_3_1_4_0_1 : frontier 4 6 w2437_state_6_1_0_3_1_4_0_1 = [] := by decide +kernel
theorem w2437_closed_6_1_0_3_1_4_0_1 : cutEval 4 w2437_state_6_1_0_3_1_4_0_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_6_1_0_3_1_4_0_1]
  rfl
#print axioms w2437_closed_6_1_0_3_1_4_0_1
end ShanDenseSearch
