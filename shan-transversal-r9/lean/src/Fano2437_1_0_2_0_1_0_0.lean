import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_2_0_1_0_0 : CutState := ⟨13,[6152,9217,8708,2562,1552,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036]),(false,[2068,4116]),(false,[4132]),(false,[]),(false,[208,336,2128,4176]),(false,[608,4192])],1,10⟩
theorem w2437_empty_1_0_2_0_1_0_0 : frontier 4 6 w2437_state_1_0_2_0_1_0_0 = [] := by decide +kernel
theorem w2437_closed_1_0_2_0_1_0_0 : cutEval 4 w2437_state_1_0_2_0_1_0_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_1_0_2_0_1_0_0]
  rfl
#print axioms w2437_closed_1_0_2_0_1_0_0
end ShanDenseSearch
