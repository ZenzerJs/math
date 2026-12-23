import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_3_1_0
import Fano2437_7_0_3_1_1
import Fano2437_7_0_3_1_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_3_1 : CutState := ⟨16,[1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],4,10⟩
theorem w2437_kids_7_0_3_1 : frontier 4 1 w2437_state_7_0_3_1 = [w2437_state_7_0_3_1_0,w2437_state_7_0_3_1_1,w2437_state_7_0_3_1_2] := by decide +kernel
theorem w2437_closed_7_0_3_1 : cutEval 4 w2437_state_7_0_3_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_3_1]
  simp [w2437_closed_7_0_3_1_0,w2437_closed_7_0_3_1_1,w2437_closed_7_0_3_1_2]
#print axioms w2437_closed_7_0_3_1
end ShanDenseSearch
