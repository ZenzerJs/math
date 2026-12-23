import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_1_3 : CutState := ⟨15,[8720,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6152,6160,6176]),(true,[10242,10248]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[1060]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128]),(false,[608,1120])],3,10⟩
theorem w2437_empty_5_0_4_1_3 : frontier 4 4 w2437_state_5_0_4_1_3 = [] := by decide +kernel
theorem w2437_closed_5_0_4_1_3 : cutEval 4 w2437_state_5_0_4_1_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_4_1_3]
  rfl
#print axioms w2437_closed_5_0_4_1_3
end ShanDenseSearch
