import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_3_0_0 : CutState := ⟨15,[4609,1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9248]),(true,[6152,6160]),(true,[10241,10244,10248,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_7_1_3_0_0 : frontier 4 4 w2437_state_7_1_3_0_0 = [] := by decide +kernel
theorem w2437_closed_7_1_3_0_0 : cutEval 4 w2437_state_7_1_3_0_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_1_3_0_0]
  rfl
#print axioms w2437_closed_7_1_3_0_0
end ShanDenseSearch
