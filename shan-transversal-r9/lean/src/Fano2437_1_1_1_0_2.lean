import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_0_2 : CutState := ⟨15,[8720,2561,1544,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[578,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,1104,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_1_1_1_0_2 : frontier 4 4 w2437_state_1_1_1_0_2 = [] := by decide +kernel
theorem w2437_closed_1_1_1_0_2 : cutEval 4 w2437_state_1_1_1_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_1_1_0_2]
  rfl
#print axioms w2437_closed_1_1_1_0_2
end ShanDenseSearch
