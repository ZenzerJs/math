import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_2_1_0_5 : CutState := ⟨11,[4113,6152,9220,4612,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,8225]),(false,[138]),(false,[146,530,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140]),(false,[148,276,2068]),(false,[292,2084]),(false,[324,2116]),(false,[208]),(false,[])],0,10⟩
theorem w2436_frontier_0_1_2_1_2_1_0_5 : frontier 4 2 w2436_state_0_1_2_1_2_1_0_5 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_2_1_0_5 : cutEval 4 w2436_state_0_1_2_1_2_1_0_5 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_1_2_1_2_1_0_5]
  rfl
#print axioms w2436_closed_0_1_2_1_2_1_0_5
end ShanDenseSearch
