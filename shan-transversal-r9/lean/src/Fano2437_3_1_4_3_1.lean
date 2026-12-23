import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_4_3_1 : CutState := ⟨15,[4640,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9224]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[2144])],3,10⟩
theorem w2437_empty_3_1_4_3_1 : frontier 4 3 w2437_state_3_1_4_3_1 = [] := by decide +kernel
theorem w2437_closed_3_1_4_3_1 : cutEval 4 w2437_state_3_1_4_3_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_1_4_3_1]
  rfl
#print axioms w2437_closed_3_1_4_3_1
end ShanDenseSearch
