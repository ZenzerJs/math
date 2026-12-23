import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_4_3_0_0
import Fano2437_5_0_3_4_3_0_1
import Fano2437_5_0_3_4_3_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_4_3_0 : CutState := ⟨14,[9217,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(true,[10242,10244]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[1120,8288])],2,10⟩
theorem w2437_kids_5_0_3_4_3_0 : frontier 4 1 w2437_state_5_0_3_4_3_0 = [w2437_state_5_0_3_4_3_0_0,w2437_state_5_0_3_4_3_0_1,w2437_state_5_0_3_4_3_0_2] := by decide +kernel
theorem w2437_closed_5_0_3_4_3_0 : cutEval 4 w2437_state_5_0_3_4_3_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3_4_3_0]
  simp [w2437_closed_5_0_3_4_3_0_0,w2437_closed_5_0_3_4_3_0_1,w2437_closed_5_0_3_4_3_0_2]
#print axioms w2437_closed_5_0_3_4_3_0
end ShanDenseSearch
