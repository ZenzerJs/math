import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_1_3_0 : CutState := ⟨15,[4612,2576,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9224]),(true,[6145,6152,6176]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,1090]),(false,[140,1036,2060]),(false,[148]),(false,[2084]),(false,[196,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_6_1_1_3_0 : frontier 4 4 w2437_state_6_1_1_3_0 = [] := by decide +kernel
theorem w2437_closed_6_1_1_3_0 : cutEval 4 w2437_state_6_1_1_3_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_1_1_3_0]
  rfl
#print axioms w2437_closed_6_1_1_3_0
end ShanDenseSearch
