import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_0_1_3 : CutState := ⟨14,[8736,4624,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6148,6152,6176]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[2116,4164]),(false,[1104]),(false,[224,1120])],2,10⟩
theorem w2437_empty_4_0_3_0_1_3 : frontier 4 3 w2437_state_4_0_3_0_1_3 = [] := by decide +kernel
theorem w2437_closed_4_0_3_0_1_3 : cutEval 4 w2437_state_4_0_3_0_1_3 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_3_0_1_3]
  rfl
#print axioms w2437_closed_4_0_3_0_1_3
end ShanDenseSearch
