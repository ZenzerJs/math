import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_0_4_0_2_2 : CutState := ⟨14,[9220,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,10⟩
theorem w2437_empty_2_0_4_0_2_2 : frontier 4 3 w2437_state_2_0_4_0_2_2 = [] := by decide +kernel
theorem w2437_closed_2_0_4_0_2_2 : cutEval 4 w2437_state_2_0_4_0_2_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_2_0_4_0_2_2]
  rfl
#print axioms w2437_closed_2_0_4_0_2_2
end ShanDenseSearch
