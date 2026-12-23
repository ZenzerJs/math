import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_0_4_3 : CutState := ⟨15,[8720,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248]),(false,[145,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[1120,8288])],3,10⟩
theorem w2437_empty_5_1_0_4_3 : frontier 4 4 w2437_state_5_1_0_4_3 = [] := by decide +kernel
theorem w2437_closed_5_1_0_4_3 : cutEval 4 w2437_state_5_1_0_4_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_0_4_3]
  rfl
#print axioms w2437_closed_5_1_0_4_3
end ShanDenseSearch
