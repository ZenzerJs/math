import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_4_0_2_0
import Fano2437_5_0_3_4_0_2_1
import Fano2437_5_0_3_4_0_2_2
import Fano2437_5_0_3_4_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_4_0_2 : CutState := ⟨14,[9224,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_kids_5_0_3_4_0_2 : frontier 4 1 w2437_state_5_0_3_4_0_2 = [w2437_state_5_0_3_4_0_2_0,w2437_state_5_0_3_4_0_2_1,w2437_state_5_0_3_4_0_2_2,w2437_state_5_0_3_4_0_2_3] := by decide +kernel
theorem w2437_closed_5_0_3_4_0_2 : cutEval 4 w2437_state_5_0_3_4_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3_4_0_2]
  simp [w2437_closed_5_0_3_4_0_2_0,w2437_closed_5_0_3_4_0_2_1,w2437_closed_5_0_3_4_0_2_2,w2437_closed_5_0_3_4_0_2_3]
#print axioms w2437_closed_5_0_3_4_0_2
end ShanDenseSearch
