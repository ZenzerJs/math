import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_2_0_3_0_0
import Fano2437_2_0_3_0_1
import Fano2437_2_0_3_0_2
import Fano2437_2_0_3_0_3
import Fano2437_2_0_3_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_3_0 : CutState := ⟨16,[4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,10⟩
theorem w2437_kids_2_0_3_0 : frontier 4 1 w2437_state_2_0_3_0 = [w2437_state_2_0_3_0_0,w2437_state_2_0_3_0_1,w2437_state_2_0_3_0_2,w2437_state_2_0_3_0_3,w2437_state_2_0_3_0_4] := by decide +kernel
theorem w2437_closed_2_0_3_0 : cutEval 4 w2437_state_2_0_3_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_2_0_3_0]
  simp [w2437_closed_2_0_3_0_0,w2437_closed_2_0_3_0_1,w2437_closed_2_0_3_0_2,w2437_closed_2_0_3_0_3,w2437_closed_2_0_3_0_4]
#print axioms w2437_closed_2_0_3_0
end ShanDenseSearch
