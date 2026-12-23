import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_1_4 : CutState := ⟨15,[8736,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[1044]),(false,[164,1060,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,10⟩
theorem w2437_empty_5_0_1_1_4 : frontier 4 4 w2437_state_5_0_1_1_4 = [] := by decide +kernel
theorem w2437_closed_5_0_1_1_4 : cutEval 4 w2437_state_5_0_1_1_4 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_1_1_4]
  rfl
#print axioms w2437_closed_5_0_1_1_4
end ShanDenseSearch
