import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_3_2 : CutState := ⟨15,[4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232]),(true,[6146,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,1044,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],3,10⟩
theorem w2437_empty_7_0_2_3_2 : frontier 4 3 w2437_state_7_0_2_3_2 = [] := by decide +kernel
theorem w2437_closed_7_0_2_3_2 : cutEval 4 w2437_state_7_0_2_3_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_3_2]
  rfl
#print axioms w2437_closed_7_0_2_3_2
end ShanDenseSearch
