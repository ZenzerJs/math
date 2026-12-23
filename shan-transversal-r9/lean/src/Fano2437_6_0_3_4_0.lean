import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_3_4_0_0
import Fano2437_6_0_3_4_0_1
import Fano2437_6_0_3_4_0_2
import Fano2437_6_0_3_4_0_3
import Fano2437_6_0_3_4_0_4
import Fano2437_6_0_3_4_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_3_4_0 : CutState := ⟨15,[4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,10⟩
theorem w2437_kids_6_0_3_4_0 : frontier 4 1 w2437_state_6_0_3_4_0 = [w2437_state_6_0_3_4_0_0,w2437_state_6_0_3_4_0_1,w2437_state_6_0_3_4_0_2,w2437_state_6_0_3_4_0_3,w2437_state_6_0_3_4_0_4,w2437_state_6_0_3_4_0_5] := by decide +kernel
theorem w2437_closed_6_0_3_4_0 : cutEval 4 w2437_state_6_0_3_4_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_3_4_0]
  simp [w2437_closed_6_0_3_4_0_0,w2437_closed_6_0_3_4_0_1,w2437_closed_6_0_3_4_0_2,w2437_closed_6_0_3_4_0_3,w2437_closed_6_0_3_4_0_4,w2437_closed_6_0_3_4_0_5]
#print axioms w2437_closed_6_0_3_4_0
end ShanDenseSearch
