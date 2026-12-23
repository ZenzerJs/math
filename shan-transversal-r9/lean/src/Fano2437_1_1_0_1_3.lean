import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_0_1_3 : CutState := ⟨15,[8736,2564,1538,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,4106,8202]),(false,[]),(false,[4130]),(false,[4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,10⟩
theorem w2437_empty_1_1_0_1_3 : frontier 4 4 w2437_state_1_1_0_1_3 = [] := by decide +kernel
theorem w2437_closed_1_1_0_1_3 : cutEval 4 w2437_state_1_1_0_1_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_1_0_1_3]
  rfl
#print axioms w2437_closed_1_1_0_1_3
end ShanDenseSearch
