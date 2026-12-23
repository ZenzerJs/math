import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_3_1 : CutState := ⟨15,[4610,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],3,10⟩
theorem w2437_empty_7_0_2_3_1 : frontier 4 3 w2437_state_7_0_2_3_1 = [] := by decide +kernel
theorem w2437_closed_7_0_2_3_1 : cutEval 4 w2437_state_7_0_2_3_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_3_1]
  rfl
#print axioms w2437_closed_7_0_2_3_1
end ShanDenseSearch
