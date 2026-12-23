import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_2_3_4 : CutState := ⟨15,[8736,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],3,10⟩
theorem w2437_empty_2_0_2_3_4 : frontier 4 4 w2437_state_2_0_2_3_4 = [] := by decide +kernel
theorem w2437_closed_2_0_2_3_4 : cutEval 4 w2437_state_2_0_2_3_4 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_0_2_3_4]
  rfl
#print axioms w2437_closed_2_0_2_3_4
end ShanDenseSearch
