import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_3_3 : CutState := ⟨16,[2576,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[10241,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],4,10⟩
theorem w2437_empty_3_1_3_3 : frontier 4 5 w2437_state_3_1_3_3 = [] := by decide +kernel
theorem w2437_closed_3_1_3_3 : cutEval 4 w2437_state_3_1_3_3 = false := by
  rw [← frontier_correct 4 5,w2437_empty_3_1_3_3]
  rfl
#print axioms w2437_closed_3_1_3_3
end ShanDenseSearch
