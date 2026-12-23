import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_3_2 : CutState := ⟨15,[4640,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[6145,6148,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[2144])],3,10⟩
theorem w2437_empty_0_1_0_3_2 : frontier 4 4 w2437_state_0_1_0_3_2 = [] := by decide +kernel
theorem w2437_closed_0_1_0_3_2 : cutEval 4 w2437_state_0_1_0_3_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_0_1_0_3_2]
  rfl
#print axioms w2437_closed_0_1_0_3_2
end ShanDenseSearch
