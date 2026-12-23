import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_1_0_0_1 : CutState := ⟨13,[6160,9217,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,2082,4130]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,4132]),(false,[196]),(false,[208,336,1104,8272]),(false,[352,2144])],1,10⟩
theorem w2437_empty_6_0_2_1_0_0_1 : frontier 4 2 w2437_state_6_0_2_1_0_0_1 = [] := by decide +kernel
theorem w2437_closed_6_0_2_1_0_0_1 : cutEval 4 w2437_state_6_0_2_1_0_0_1 = false := by
  rw [← frontier_correct 4 2,w2437_empty_6_0_2_1_0_0_1]
  rfl
#print axioms w2437_closed_6_0_2_1_0_0_1
end ShanDenseSearch
