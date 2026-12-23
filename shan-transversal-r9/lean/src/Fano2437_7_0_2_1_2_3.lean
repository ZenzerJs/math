import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_2_3 : CutState := ⟨14,[9248,4612,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[2058,4106]),(false,[530,1042]),(false,[162,546,2082,4130]),(false,[2114,4162]),(false,[140,2060]),(false,[148,276,1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224])],2,10⟩
theorem w2437_empty_7_0_2_1_2_3 : frontier 4 3 w2437_state_7_0_2_1_2_3 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_2_3 : cutEval 4 w2437_state_7_0_2_1_2_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_1_2_3]
  rfl
#print axioms w2437_closed_7_0_2_1_2_3
end ShanDenseSearch
