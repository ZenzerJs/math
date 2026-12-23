import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_2_0 : CutState := ⟨15,[8705,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_2_0_2_2_0 : frontier 4 4 w2437_state_2_0_2_2_0 = [] := by decide +kernel
theorem w2437_closed_2_0_2_2_0 : cutEval 4 w2437_state_2_0_2_2_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_2_2_0]
  rfl
#print axioms w2437_closed_2_0_2_2_0
end ShanDenseSearch
