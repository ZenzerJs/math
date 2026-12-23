import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_1_0 : CutState := ⟨14,[9217,4610,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,10⟩
theorem w2437_empty_7_0_2_1_1_0 : frontier 4 5 w2437_state_7_0_2_1_1_0 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_1_0 : cutEval 4 w2437_state_7_0_2_1_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_2_1_1_0]
  rfl
#print axioms w2437_closed_7_0_2_1_1_0
end ShanDenseSearch
