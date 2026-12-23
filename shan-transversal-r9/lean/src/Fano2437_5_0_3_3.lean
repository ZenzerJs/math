import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_3_0
import Fano2437_5_0_3_3_1
import Fano2437_5_0_3_3_2
import Fano2437_5_0_3_3_3
import Fano2437_5_0_3_3_4
import Fano2437_5_0_3_3_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_3 : CutState := ⟨16,[2576,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,4114]),(false,[2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],4,10⟩
theorem w2437_kids_5_0_3_3 : frontier 4 1 w2437_state_5_0_3_3 = [w2437_state_5_0_3_3_0,w2437_state_5_0_3_3_1,w2437_state_5_0_3_3_2,w2437_state_5_0_3_3_3,w2437_state_5_0_3_3_4,w2437_state_5_0_3_3_5] := by decide +kernel
theorem w2437_closed_5_0_3_3 : cutEval 4 w2437_state_5_0_3_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3_3]
  simp [w2437_closed_5_0_3_3_0,w2437_closed_5_0_3_3_1,w2437_closed_5_0_3_3_2,w2437_closed_5_0_3_3_3,w2437_closed_5_0_3_3_4,w2437_closed_5_0_3_3_5]
#print axioms w2437_closed_5_0_3_3
end ShanDenseSearch
