import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_1_3_0
import Fano2437_1_0_1_3_1
import Fano2437_1_0_1_3_2
import Fano2437_1_0_1_3_3
import Fano2437_1_0_1_3_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_3 : CutState := ⟨16,[2592,1544,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,4176]),(false,[224,1120,4192,8288])],4,10⟩
theorem w2437_kids_1_0_1_3 : frontier 4 1 w2437_state_1_0_1_3 = [w2437_state_1_0_1_3_0,w2437_state_1_0_1_3_1,w2437_state_1_0_1_3_2,w2437_state_1_0_1_3_3,w2437_state_1_0_1_3_4] := by decide +kernel
theorem w2437_closed_1_0_1_3 : cutEval 4 w2437_state_1_0_1_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_1_3]
  simp [w2437_closed_1_0_1_3_0,w2437_closed_1_0_1_3_1,w2437_closed_1_0_1_3_2,w2437_closed_1_0_1_3_3,w2437_closed_1_0_1_3_4]
#print axioms w2437_closed_1_0_1_3
end ShanDenseSearch
