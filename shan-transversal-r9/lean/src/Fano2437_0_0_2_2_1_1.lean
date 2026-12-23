import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_1_1 : CutState := ⟨14,[8708,4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,4108]),(false,[148,1044,2068,4116]),(false,[164,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,10⟩
theorem w2437_empty_0_0_2_2_1_1 : frontier 4 3 w2437_state_0_0_2_2_1_1 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_1_1 : cutEval 4 w2437_state_0_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_0_2_2_1_1]
  rfl
#print axioms w2437_closed_0_0_2_2_1_1
end ShanDenseSearch
