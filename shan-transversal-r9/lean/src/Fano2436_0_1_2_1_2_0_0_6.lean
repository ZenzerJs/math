import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_0_0_6 : CutState := ⟨11,[8209,6152,9218,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,2081,4129]),(false,[138]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[194,578,4162]),(false,[140]),(false,[148,276]),(false,[292,8228]),(false,[324,8260]),(false,[208]),(false,[])],0,10⟩
theorem w2436_frontier_0_1_2_1_2_0_0_6 : frontier 4 2 w2436_state_0_1_2_1_2_0_0_6 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_0_0_6 : cutEval 4 w2436_state_0_1_2_1_2_0_0_6 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_1_2_1_2_0_0_6]
  rfl
#print axioms w2436_closed_0_1_2_1_2_0_0_6
end ShanDenseSearch
