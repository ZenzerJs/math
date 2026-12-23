import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_1_0 : CutState := ⟨15,[8705,4610,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_2_0_2_1_0 : frontier 4 4 w2437_state_2_0_2_1_0 = [] := by decide +kernel
theorem w2437_closed_2_0_2_1_0 : cutEval 4 w2437_state_2_0_2_1_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_2_1_0]
  rfl
#print axioms w2437_closed_2_0_2_1_0
end ShanDenseSearch
