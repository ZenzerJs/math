import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_3_0_3_0_0 : CutState := ⟨13,[6152,9217,8736,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145]),(false,[161]),(false,[138,266,522,1034,8202]),(false,[530,1042]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,268,524,1036,8204]),(false,[532,1044]),(false,[164,292,1060,2084]),(false,[196]),(false,[592]),(false,[352,2144])],1,10⟩
theorem w2437_empty_2_0_3_0_3_0_0 : frontier 4 2 w2437_state_2_0_3_0_3_0_0 = [] := by decide +kernel
theorem w2437_closed_2_0_3_0_3_0_0 : cutEval 4 w2437_state_2_0_3_0_3_0_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_3_0_3_0_0]
  rfl
#print axioms w2437_closed_2_0_3_0_3_0_0
end ShanDenseSearch
