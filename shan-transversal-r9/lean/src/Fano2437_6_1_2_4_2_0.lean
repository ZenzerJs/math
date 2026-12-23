import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_4_2_0 : CutState := ⟨14,[9218,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[530,4114]),(false,[162,4130]),(false,[194,578,4162]),(false,[140,1036,2060]),(false,[]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_6_1_2_4_2_0 : frontier 4 4 w2437_state_6_1_2_4_2_0 = [] := by decide +kernel
theorem w2437_closed_6_1_2_4_2_0 : cutEval 4 w2437_state_6_1_2_4_2_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_1_2_4_2_0]
  rfl
#print axioms w2437_closed_6_1_2_4_2_0
end ShanDenseSearch
