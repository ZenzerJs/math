import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_0_0_1_1 : CutState := ⟨13,[6152,9220,8705,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_empty_5_0_2_0_0_1_1 : frontier 4 6 w2437_state_5_0_2_0_0_1_1 = [] := by decide +kernel
theorem w2437_closed_5_0_2_0_0_1_1 : cutEval 4 w2437_state_5_0_2_0_0_1_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_5_0_2_0_0_1_1]
  rfl
#print axioms w2437_closed_5_0_2_0_0_1_1
end ShanDenseSearch
