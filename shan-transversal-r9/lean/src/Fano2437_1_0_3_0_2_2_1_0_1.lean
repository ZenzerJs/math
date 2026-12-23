import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_0_2_2_1_0_1 : CutState := ⟨11,[529,10256,6152,9220,8712,2562,1568,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,266,1034]),(false,[146,1042]),(false,[8226]),(false,[8258]),(false,[140,268]),(false,[4116]),(false,[2084]),(false,[2116,4164]),(false,[]),(false,[])],0,9⟩
theorem w2437_empty_1_0_3_0_2_2_1_0_1 : frontier 4 1 w2437_state_1_0_3_0_2_2_1_0_1 = [] := by decide +kernel
theorem w2437_closed_1_0_3_0_2_2_1_0_1 : cutEval 4 w2437_state_1_0_3_0_2_2_1_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_3_0_2_2_1_0_1]
  rfl
#print axioms w2437_closed_1_0_3_0_2_2_1_0_1
end ShanDenseSearch
