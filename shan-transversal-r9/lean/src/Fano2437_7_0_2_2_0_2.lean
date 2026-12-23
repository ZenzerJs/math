import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_2_0_2 : CutState := ⟨14,[9220,4609,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10256,10272]),(false,[145,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,8210]),(false,[162,546,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[148,276,2068,4116]),(false,[164,548,4132]),(false,[196,2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_7_0_2_2_0_2 : frontier 4 3 w2437_state_7_0_2_2_0_2 = [] := by decide +kernel
theorem w2437_closed_7_0_2_2_0_2 : cutEval 4 w2437_state_7_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_2_2_0_2]
  rfl
#print axioms w2437_closed_7_0_2_2_0_2
end ShanDenseSearch
