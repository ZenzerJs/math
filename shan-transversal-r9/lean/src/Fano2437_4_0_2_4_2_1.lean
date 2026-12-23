import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_2_4_2_1 : CutState := ⟨14,[8706,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6152,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_4_0_2_4_2_1 : frontier 4 6 w2437_state_4_0_2_4_2_1 = [] := by decide +kernel
theorem w2437_closed_4_0_2_4_2_1 : cutEval 4 w2437_state_4_0_2_4_2_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_4_0_2_4_2_1]
  rfl
#print axioms w2437_closed_4_0_2_4_2_1
end ShanDenseSearch
