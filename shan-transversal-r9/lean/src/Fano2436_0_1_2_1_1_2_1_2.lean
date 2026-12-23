import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_2_1_1_2_1_2 : CutState := ⟨11,[529,6152,9220,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140]),(false,[148,2068,4116]),(false,[164,2084]),(false,[196,2116]),(false,[208]),(false,[])],0,10⟩
theorem w2436_frontier_0_1_2_1_1_2_1_2 : frontier 4 2 w2436_state_0_1_2_1_1_2_1_2 = [] := by decide +kernel
theorem w2436_closed_0_1_2_1_1_2_1_2 : cutEval 4 w2436_state_0_1_2_1_1_2_1_2 = false := by
  rw [← frontier_correct 4 2, w2436_frontier_0_1_2_1_1_2_1_2]
  rfl
#print axioms w2436_closed_0_1_2_1_1_2_1_2
end ShanDenseSearch
