import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_3_1 : CutState := ⟨15,[8706,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[1044]),(false,[548]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],3,10⟩
theorem w2437_empty_5_0_1_3_1 : frontier 4 4 w2437_state_5_0_1_3_1 = [] := by decide +kernel
theorem w2437_closed_5_0_1_3_1 : cutEval 4 w2437_state_5_0_1_3_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_1_3_1]
  rfl
#print axioms w2437_closed_5_0_1_3_1
end ShanDenseSearch
