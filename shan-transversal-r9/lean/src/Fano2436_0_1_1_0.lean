import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_1_1_0 : CutState := ⟨15,[1538,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9224,9232,9248]),(true,[6148,6152]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,8226]),(false,[194,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem w2436_frontier_0_1_1_0 : frontier 4 5 w2436_state_0_1_1_0 = [] := by decide +kernel
theorem w2436_closed_0_1_1_0 : cutEval 4 w2436_state_0_1_1_0 = false := by
  rw [← frontier_correct 4 5, w2436_frontier_0_1_1_0]
  rfl
#print axioms w2436_closed_0_1_1_0
end ShanDenseSearch
