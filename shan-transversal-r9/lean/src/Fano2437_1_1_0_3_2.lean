import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_0_3_2 : CutState := ⟨15,[8712,2576,1538,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[4130]),(false,[194,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[1104,8272]),(false,[608])],3,10⟩
theorem w2437_empty_1_1_0_3_2 : frontier 4 4 w2437_state_1_1_0_3_2 = [] := by decide +kernel
theorem w2437_closed_1_1_0_3_2 : cutEval 4 w2437_state_1_1_0_3_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_1_0_3_2]
  rfl
#print axioms w2437_closed_1_1_0_3_2
end ShanDenseSearch
