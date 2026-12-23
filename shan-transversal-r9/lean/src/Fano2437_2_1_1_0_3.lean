import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_1_0_3 : CutState := ⟨15,[8720,4612,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,1090]),(false,[140,1036,2060]),(false,[148,2068]),(false,[]),(false,[196,2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_2_1_1_0_3 : frontier 4 4 w2437_state_2_1_1_0_3 = [] := by decide +kernel
theorem w2437_closed_2_1_1_0_3 : cutEval 4 w2437_state_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_1_0_3]
  rfl
#print axioms w2437_closed_2_1_1_0_3
end ShanDenseSearch
