import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_1_0_3 : CutState := ⟨11,[1041,6152,9220,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129,8225]),(false,[138]),(false,[146,530]),(false,[546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208]),(false,[])],0,10⟩
theorem w2436_frontier_0_1_2_1_2_1_0_3 : frontier 4 2 w2436_state_0_1_2_1_2_1_0_3 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_1_0_3 : cutEval 4 w2436_state_0_1_2_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_1_2_1_2_1_0_3]
  rfl
#print axioms w2436_closed_0_1_2_1_2_1_0_3
end ShanDenseSearch
