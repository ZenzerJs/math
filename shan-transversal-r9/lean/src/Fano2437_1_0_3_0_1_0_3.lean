import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_3_0_1_0_3 : CutState := ⟨13,[9217,8708,2562,1568,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[4116]),(false,[2084,4132]),(false,[]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],2,10⟩
theorem w2437_empty_1_0_3_0_1_0_3 : frontier 4 1 w2437_state_1_0_3_0_1_0_3 = [] := by decide +kernel
theorem w2437_closed_1_0_3_0_1_0_3 : cutEval 4 w2437_state_1_0_3_0_1_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_1_0_3_0_1_0_3]
  rfl
#print axioms w2437_closed_1_0_3_0_1_0_3
end ShanDenseSearch
