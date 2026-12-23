import ShanDenseFanoU4W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w7state1_1_0 : CutState := ⟨14,[1540,2308,7,56,73,82,896,3200,12416,5376],[(true,[2561,2562,2568,2576,2592]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6146,6152,6160,6176]),(true,[10241,10242,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[162,4130]),(false,[140,4108,8204]),(false,[148,4116,8212]),(false,[164,4132,8228]),(false,[196,4164,8260]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem exact_w7state1_1_0 : (ownerCutU4W7 24 (4608,8448) 1 1)[0]? = some w7state1_1_0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w7state1_1_0 : frontier 4 6 w7state1_1_0 = [] := by decide +kernel
theorem closedW7_1_1_0 : cutAt 4 (ownerCutU4W7 24 (4608,8448) 1 1) 0 = false := by
  unfold cutAt
  rw [exact_w7state1_1_0]
  change cutEval 4 w7state1_1_0 = false
  rw [← frontier_correct 4 6,empty_w7state1_1_0]
  rfl
#print axioms closedW7_1_1_0
end ShanDenseSearch
