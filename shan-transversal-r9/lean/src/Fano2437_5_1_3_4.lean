import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_1_3_4_0
import Fano2437_5_1_3_4_1
import Fano2437_5_1_3_4_2
import Fano2437_5_1_3_4_3
import Fano2437_5_1_3_4_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_4 : CutState := ⟨16,[2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10248]),(false,[145,529,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],4,10⟩
theorem w2437_kids_5_1_3_4 : frontier 4 1 w2437_state_5_1_3_4 = [w2437_state_5_1_3_4_0,w2437_state_5_1_3_4_1,w2437_state_5_1_3_4_2,w2437_state_5_1_3_4_3,w2437_state_5_1_3_4_4] := by decide +kernel
theorem w2437_closed_5_1_3_4 : cutEval 4 w2437_state_5_1_3_4 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_1_3_4]
  simp [w2437_closed_5_1_3_4_0,w2437_closed_5_1_3_4_1,w2437_closed_5_1_3_4_2,w2437_closed_5_1_3_4_3,w2437_closed_5_1_3_4_4]
#print axioms w2437_closed_5_1_3_4
end ShanDenseSearch
