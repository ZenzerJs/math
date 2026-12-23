import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_0_4_0 : CutState := ⟨15,[8706,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,10⟩
theorem w2437_empty_5_1_0_4_0 : frontier 4 4 w2437_state_5_1_0_4_0 = [] := by decide +kernel
theorem w2437_closed_5_1_0_4_0 : cutEval 4 w2437_state_5_1_0_4_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_0_4_0]
  rfl
#print axioms w2437_closed_5_1_0_4_0
end ShanDenseSearch
