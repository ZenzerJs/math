import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_2_2_2 : CutState := ⟨14,[9224,8708,2568,1568,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,4106]),(false,[530,1042,8210]),(false,[8226]),(false,[8258]),(false,[140,268,4108]),(false,[148,1044,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[592]),(false,[])],2,10⟩
theorem w2437_empty_1_0_3_2_2_2 : frontier 4 7 w2437_state_1_0_3_2_2_2 = [] := by decide +kernel
theorem w2437_closed_1_0_3_2_2_2 : cutEval 4 w2437_state_1_0_3_2_2_2 = false := by
  rw [← frontier_correct 4 7,w2437_empty_1_0_3_2_2_2]
  rfl
#print axioms w2437_closed_1_0_3_2_2_2
end ShanDenseSearch
