import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_0_3_1_1 : CutState := ⟨14,[8708,4616,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6145,6148,6176]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_4_1_0_3_1_1 : frontier 4 6 w2437_state_4_1_0_3_1_1 = [] := by decide +kernel
theorem w2437_closed_4_1_0_3_1_1 : cutEval 4 w2437_state_4_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_4_1_0_3_1_1]
  rfl
#print axioms w2437_closed_4_1_0_3_1_1
end ShanDenseSearch
