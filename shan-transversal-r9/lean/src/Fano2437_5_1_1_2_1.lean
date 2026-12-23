import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_1_2_1 : CutState := ⟨15,[8706,2568,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,1036,4108]),(false,[]),(false,[]),(false,[]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_5_1_1_2_1 : frontier 4 1 w2437_state_5_1_1_2_1 = [] := by decide +kernel
theorem w2437_closed_5_1_1_2_1 : cutEval 4 w2437_state_5_1_1_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_1_1_2_1]
  rfl
#print axioms w2437_closed_5_1_1_2_1
end ShanDenseSearch
