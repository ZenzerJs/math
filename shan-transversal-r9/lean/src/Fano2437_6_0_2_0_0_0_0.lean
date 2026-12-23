import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_0_0_0_0 : CutState := ⟨13,[6152,9217,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145]),(false,[161]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194]),(false,[140,524,1036]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,10⟩
theorem w2437_empty_6_0_2_0_0_0_0 : frontier 4 6 w2437_state_6_0_2_0_0_0_0 = [] := by decide +kernel
theorem w2437_closed_6_0_2_0_0_0_0 : cutEval 4 w2437_state_6_0_2_0_0_0_0 = false := by
  rw [← frontier_correct 4 6,w2437_empty_6_0_2_0_0_0_0]
  rfl
#print axioms w2437_closed_6_0_2_0_0_0_0
end ShanDenseSearch
