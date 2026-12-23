import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_3_0 : CutState := ⟨15,[8705,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[8260]),(false,[208,336,1104,8272]),(false,[2144])],3,10⟩
theorem w2437_empty_5_0_2_3_0 : frontier 4 4 w2437_state_5_0_2_3_0 = [] := by decide +kernel
theorem w2437_closed_5_0_2_3_0 : cutEval 4 w2437_state_5_0_2_3_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_2_3_0]
  rfl
#print axioms w2437_closed_5_0_2_3_0
end ShanDenseSearch
