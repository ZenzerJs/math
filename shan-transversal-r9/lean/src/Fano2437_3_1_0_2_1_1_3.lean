import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_2_1_1_3 : CutState := ⟨13,[8708,4624,2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[2084,4132]),(false,[196,324,2116]),(false,[2128]),(false,[608,2144,4192])],2,10⟩
theorem w2437_empty_3_1_0_2_1_1_3 : frontier 4 1 w2437_state_3_1_0_2_1_1_3 = [] := by decide +kernel
theorem w2437_closed_3_1_0_2_1_1_3 : cutEval 4 w2437_state_3_1_0_2_1_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_3_1_0_2_1_1_3]
  rfl
#print axioms w2437_closed_3_1_0_2_1_1_3
end ShanDenseSearch
