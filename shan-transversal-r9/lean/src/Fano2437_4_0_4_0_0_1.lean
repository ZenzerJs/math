import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_0_0_1 : CutState := ⟨14,[8712,4609,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6148,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,10⟩
theorem w2437_empty_4_0_4_0_0_1 : frontier 4 3 w2437_state_4_0_4_0_0_1 = [] := by decide +kernel
theorem w2437_closed_4_0_4_0_0_1 : cutEval 4 w2437_state_4_0_4_0_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_4_0_0_1]
  rfl
#print axioms w2437_closed_4_0_4_0_0_1
end ShanDenseSearch
