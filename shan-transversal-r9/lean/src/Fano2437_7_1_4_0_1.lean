import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_4_0_1 : CutState := ⟨15,[4640,1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224]),(true,[6145,6152]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146]),(false,[162]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120,2144])],3,10⟩
theorem w2437_empty_7_1_4_0_1 : frontier 4 4 w2437_state_7_1_4_0_1 = [] := by decide +kernel
theorem w2437_closed_7_1_4_0_1 : cutEval 4 w2437_state_7_1_4_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_1_4_0_1]
  rfl
#print axioms w2437_closed_7_1_4_0_1
end ShanDenseSearch
