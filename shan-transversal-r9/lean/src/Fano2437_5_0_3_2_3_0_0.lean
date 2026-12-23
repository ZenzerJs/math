import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_3_2_3_0_0_0
import Fano2437_5_0_3_2_3_0_0_1
import Fano2437_5_0_3_2_3_0_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_2_3_0_0 : CutState := ⟨13,[6160,9217,8736,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,290,2082]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[164,292,2084]),(false,[196,324,8260]),(false,[592]),(false,[2144])],1,10⟩
theorem w2437_kids_5_0_3_2_3_0_0 : frontier 4 1 w2437_state_5_0_3_2_3_0_0 = [w2437_state_5_0_3_2_3_0_0_0,w2437_state_5_0_3_2_3_0_0_1,w2437_state_5_0_3_2_3_0_0_2] := by decide +kernel
theorem w2437_closed_5_0_3_2_3_0_0 : cutEval 4 w2437_state_5_0_3_2_3_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_3_2_3_0_0]
  simp [w2437_closed_5_0_3_2_3_0_0_0,w2437_closed_5_0_3_2_3_0_0_1,w2437_closed_5_0_3_2_3_0_0_2]
#print axioms w2437_closed_5_0_3_2_3_0_0
end ShanDenseSearch
