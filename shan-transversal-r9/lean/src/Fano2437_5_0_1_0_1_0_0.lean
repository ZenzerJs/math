import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_0_1_0_0 : CutState := ⟨13,[6152,9217,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[592]),(false,[608])],1,10⟩
theorem w2437_empty_5_0_1_0_1_0_0 : frontier 4 2 w2437_state_5_0_1_0_1_0_0 = [] := by decide +kernel
theorem w2437_closed_5_0_1_0_1_0_0 : cutEval 4 w2437_state_5_0_1_0_1_0_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_5_0_1_0_1_0_0]
  rfl
#print axioms w2437_closed_5_0_1_0_1_0_0
end ShanDenseSearch
