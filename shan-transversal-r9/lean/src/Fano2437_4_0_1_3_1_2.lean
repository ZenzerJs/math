import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_1_3_1_2 : CutState := ⟨14,[8736,4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6148,6176]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[1044]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[1104]),(false,[2144,4192])],2,10⟩
theorem w2437_empty_4_0_1_3_1_2 : frontier 4 3 w2437_state_4_0_1_3_1_2 = [] := by decide +kernel
theorem w2437_closed_4_0_1_3_1_2 : cutEval 4 w2437_state_4_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_1_3_1_2]
  rfl
#print axioms w2437_closed_4_0_1_3_1_2
end ShanDenseSearch
