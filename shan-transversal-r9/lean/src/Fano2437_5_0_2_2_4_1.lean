import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_2_4_1 : CutState := ⟨14,[9218,8736,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,4106]),(false,[530]),(false,[162,290,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,4108]),(false,[532,1044,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[]),(false,[2144])],2,10⟩
theorem w2437_empty_5_0_2_2_4_1 : frontier 4 3 w2437_state_5_0_2_2_4_1 = [] := by decide +kernel
theorem w2437_closed_5_0_2_2_4_1 : cutEval 4 w2437_state_5_0_2_2_4_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_2_2_4_1]
  rfl
#print axioms w2437_closed_5_0_2_2_4_1
end ShanDenseSearch
