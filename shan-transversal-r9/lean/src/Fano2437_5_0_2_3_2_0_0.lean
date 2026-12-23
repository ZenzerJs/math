import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_3_2_0_0 : CutState := ⟨13,[6152,9217,8708,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036]),(false,[148,276,1044,4116]),(false,[2084,4132]),(false,[196,324]),(false,[208,336]),(false,[2144])],1,10⟩
theorem w2437_empty_5_0_2_3_2_0_0 : frontier 4 6 w2437_state_5_0_2_3_2_0_0 = [] := by decide +kernel
theorem w2437_closed_5_0_2_3_2_0_0 : cutEval 4 w2437_state_5_0_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_0_2_3_2_0_0]
  rfl
#print axioms w2437_closed_5_0_2_3_2_0_0
end ShanDenseSearch
