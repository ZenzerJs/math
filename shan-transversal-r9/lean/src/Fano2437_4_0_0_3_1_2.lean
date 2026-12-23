import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_0_3_1_2 : CutState := ⟨14,[8736,4616,2576,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6148,6176]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[1104]),(false,[2144,4192])],2,10⟩
theorem w2437_empty_4_0_0_3_1_2 : frontier 4 3 w2437_state_4_0_0_3_1_2 = [] := by decide +kernel
theorem w2437_closed_4_0_0_3_1_2 : cutEval 4 w2437_state_4_0_0_3_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_0_3_1_2]
  rfl
#print axioms w2437_closed_4_0_0_3_1_2
end ShanDenseSearch
