import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_2_0_3 : CutState := ⟨14,[9224,4609,1552,8480,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244,10256]),(false,[145,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,2066,8210]),(false,[162,546,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,2068,8212]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,336,8272]),(false,[224,608,1120])],2,10⟩
theorem w2437_empty_7_0_4_2_0_3 : frontier 4 1 w2437_state_7_0_4_2_0_3 = [] := by decide +kernel
theorem w2437_closed_7_0_4_2_0_3 : cutEval 4 w2437_state_7_0_4_2_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_0_4_2_0_3]
  rfl
#print axioms w2437_closed_7_0_4_2_0_3
end ShanDenseSearch
