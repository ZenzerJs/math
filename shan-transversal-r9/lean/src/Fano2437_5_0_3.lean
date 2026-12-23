import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_0
import Fano2437_5_0_3_1
import Fano2437_5_0_3_2
import Fano2437_5_0_3_3
import Fano2437_5_0_3_4
import Fano2437_5_0_3_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3 : CutState := ⟨17,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,10⟩
theorem w2437_kids_5_0_3 : frontier 4 1 w2437_state_5_0_3 = [w2437_state_5_0_3_0,w2437_state_5_0_3_1,w2437_state_5_0_3_2,w2437_state_5_0_3_3,w2437_state_5_0_3_4,w2437_state_5_0_3_5] := by decide +kernel
theorem w2437_closed_5_0_3 : cutEval 4 w2437_state_5_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3]
  simp [w2437_closed_5_0_3_0,w2437_closed_5_0_3_1,w2437_closed_5_0_3_2,w2437_closed_5_0_3_3,w2437_closed_5_0_3_4,w2437_closed_5_0_3_5]
#print axioms w2437_closed_5_0_3
end ShanDenseSearch
