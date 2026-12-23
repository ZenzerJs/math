import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_0_0_4 : CutState := ⟨11,[2065,6152,9218,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,8225]),(false,[138]),(false,[146,530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140]),(false,[148,276,8212]),(false,[164,8228]),(false,[196,8260]),(false,[208]),(false,[])],0,10⟩
theorem w2436_frontier_0_1_2_1_2_0_0_4 : frontier 4 2 w2436_state_0_1_2_1_2_0_0_4 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_0_0_4 : cutEval 4 w2436_state_0_1_2_1_2_0_0_4 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_1_2_1_2_0_0_4]
  rfl
#print axioms w2436_closed_0_1_2_1_2_0_0_4
end ShanDenseSearch
