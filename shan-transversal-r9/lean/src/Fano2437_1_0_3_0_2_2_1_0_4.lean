import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_0_2_2_1_0_4 : CutState := ⟨11,[10256,6152,9220,8712,2562,1568,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129,8225]),(false,[138,266,1034]),(false,[146,1042]),(false,[290,8226]),(false,[322,8258]),(false,[140,268]),(false,[532,4116]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem w2437_empty_1_0_3_0_2_2_1_0_4 : frontier 4 3 w2437_state_1_0_3_0_2_2_1_0_4 = [] := by decide +kernel
theorem w2437_closed_1_0_3_0_2_2_1_0_4 : cutEval 4 w2437_state_1_0_3_0_2_2_1_0_4 = false := by
  rw [← frontier_correct 4 3,w2437_empty_1_0_3_0_2_2_1_0_4]
  rfl
#print axioms w2437_closed_1_0_3_0_2_2_1_0_4
end ShanDenseSearch
