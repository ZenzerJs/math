import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_1_3 : CutState := ⟨14,[9248,8708,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[1036,2060,4108]),(false,[1044]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[224,352,2144])],2,10⟩
theorem w2437_empty_2_0_2_1_1_3 : frontier 4 2 w2437_state_2_0_2_1_1_3 = [] := by decide +kernel
theorem w2437_closed_2_0_2_1_1_3 : cutEval 4 w2437_state_2_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_2_1_1_3]
  rfl
#print axioms w2437_closed_2_0_2_1_1_3
end ShanDenseSearch
