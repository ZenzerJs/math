import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_3_0_2_0_0 : CutState := ⟨13,[6152,9217,8712,4609,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161]),(false,[138,266,1034]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,268,1036]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[592]),(false,[])],1,10⟩
theorem w2437_empty_2_0_3_0_2_0_0 : frontier 4 2 w2437_state_2_0_3_0_2_0_0 = [] := by decide +kernel
theorem w2437_closed_2_0_3_0_2_0_0 : cutEval 4 w2437_state_2_0_3_0_2_0_0 = false := by
  rw [← frontier_correct 4 2,w2437_empty_2_0_3_0_2_0_0]
  rfl
#print axioms w2437_closed_2_0_3_0_2_0_0
end ShanDenseSearch
