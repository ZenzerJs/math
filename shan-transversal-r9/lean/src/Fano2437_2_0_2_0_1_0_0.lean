import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_0_1_0_0 : CutState := ⟨13,[6152,9217,8708,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145]),(false,[161]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_empty_2_0_2_0_1_0_0 : frontier 4 5 w2437_state_2_0_2_0_1_0_0 = [] := by decide +kernel
theorem w2437_closed_2_0_2_0_1_0_0 : cutEval 4 w2437_state_2_0_2_0_1_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_2_0_2_0_1_0_0]
  rfl
#print axioms w2437_closed_2_0_2_0_1_0_0
end ShanDenseSearch
