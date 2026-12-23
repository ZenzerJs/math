import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_3_2_0_2_3_0
import Fano2437_4_0_3_2_0_2_3_1
import Fano2437_4_0_3_2_0_2_3_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_2_0_2_3 : CutState := ⟨13,[9224,8736,4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,4106]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194,2114,4162]),(false,[140,268,4108]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196,2116,4164]),(false,[592]),(false,[])],1,10⟩
theorem w2437_kids_4_0_3_2_0_2_3 : frontier 4 1 w2437_state_4_0_3_2_0_2_3 = [w2437_state_4_0_3_2_0_2_3_0,w2437_state_4_0_3_2_0_2_3_1,w2437_state_4_0_3_2_0_2_3_2] := by decide +kernel
theorem w2437_closed_4_0_3_2_0_2_3 : cutEval 4 w2437_state_4_0_3_2_0_2_3 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_3_2_0_2_3]
  simp [w2437_closed_4_0_3_2_0_2_3_0,w2437_closed_4_0_3_2_0_2_3_1,w2437_closed_4_0_3_2_0_2_3_2]
#print axioms w2437_closed_4_0_3_2_0_2_3
end ShanDenseSearch
