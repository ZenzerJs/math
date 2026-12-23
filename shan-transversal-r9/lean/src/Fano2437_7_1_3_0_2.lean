import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_1_3_0_2 : CutState := ⟨15,[1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6145,6152,6160]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,10⟩
theorem w2437_empty_7_1_3_0_2 : frontier 4 1 w2437_state_7_1_3_0_2 = [] := by decide +kernel
theorem w2437_closed_7_1_3_0_2 : cutEval 4 w2437_state_7_1_3_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_empty_7_1_3_0_2]
  rfl
#print axioms w2437_closed_7_1_3_0_2
end ShanDenseSearch
