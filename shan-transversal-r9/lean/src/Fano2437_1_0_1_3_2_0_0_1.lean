import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3_2_0_0_1 : CutState := ⟨12,[10256,6152,9217,8708,2592,1544,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,8202]),(false,[530]),(false,[8226]),(false,[8258]),(false,[140,268]),(false,[4116]),(false,[292]),(false,[196,324]),(false,[592,4176]),(false,[])],0,10⟩
theorem w2437_empty_1_0_1_3_2_0_0_1 : frontier 4 4 w2437_state_1_0_1_3_2_0_0_1 = [] := by decide +kernel
theorem w2437_closed_1_0_1_3_2_0_0_1 : cutEval 4 w2437_state_1_0_1_3_2_0_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_1_3_2_0_0_1]
  rfl
#print axioms w2437_closed_1_0_1_3_2_0_0_1
end ShanDenseSearch
