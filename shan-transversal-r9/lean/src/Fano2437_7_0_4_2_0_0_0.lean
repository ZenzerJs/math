import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_2_0_0_0 : CutState := ⟨13,[6160,9217,4609,1552,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,8210]),(false,[162,546,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[164,548,4132]),(false,[196]),(false,[208,336,8272]),(false,[224,608,4192])],1,10⟩
theorem w2437_empty_7_0_4_2_0_0_0 : frontier 4 5 w2437_state_7_0_4_2_0_0_0 = [] := by decide +kernel
theorem w2437_closed_7_0_4_2_0_0_0 : cutEval 4 w2437_state_7_0_4_2_0_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_4_2_0_0_0]
  rfl
#print axioms w2437_closed_7_0_4_2_0_0_0
end ShanDenseSearch
