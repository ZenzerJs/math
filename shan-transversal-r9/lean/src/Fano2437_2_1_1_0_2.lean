import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_1_0_2 : CutState := ⟨15,[8712,4612,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9218]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,1058]),(false,[194,1090]),(false,[140,1036,2060]),(false,[148,2068]),(false,[164,2084]),(false,[196,2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_2_1_1_0_2 : frontier 4 4 w2437_state_2_1_1_0_2 = [] := by decide +kernel
theorem w2437_closed_2_1_1_0_2 : cutEval 4 w2437_state_2_1_1_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_1_0_2]
  rfl
#print axioms w2437_closed_2_1_1_0_2
end ShanDenseSearch
