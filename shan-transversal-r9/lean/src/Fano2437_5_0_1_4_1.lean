import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_4_1 : CutState := ⟨15,[8706,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[162,290,1058]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,10⟩
theorem w2437_empty_5_0_1_4_1 : frontier 4 4 w2437_state_5_0_1_4_1 = [] := by decide +kernel
theorem w2437_closed_5_0_1_4_1 : cutEval 4 w2437_state_5_0_1_4_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_1_4_1]
  rfl
#print axioms w2437_closed_5_0_1_4_1
end ShanDenseSearch
