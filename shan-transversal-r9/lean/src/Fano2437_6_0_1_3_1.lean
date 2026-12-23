import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_1_3_1 : CutState := ⟨15,[4616,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,4176]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_6_0_1_3_1 : frontier 4 4 w2437_state_6_0_1_3_1 = [] := by decide +kernel
theorem w2437_closed_6_0_1_3_1 : cutEval 4 w2437_state_6_0_1_3_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_1_3_1]
  rfl
#print axioms w2437_closed_6_0_1_3_1
end ShanDenseSearch
