import ShanDenseFanoU4W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w7state5_1_2 : CutState := ⟨14,[8456,2308,7,56,73,82,896,3200,12416,5376],[(true,[2561,2562,2568,2576,2592]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6146,6152,6160,6176]),(true,[10241,10242,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,2081,8225]),(false,[138,522,1034,2058,4106]),(false,[162,290,2082,4130,8226]),(false,[140,524,1036,4108]),(false,[148,532,1044,4116,8212]),(false,[164,1060,8228]),(false,[196,580,1092,4164,8260]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem exact_w7state5_1_2 : (ownerCutU4W7 24 (1536,4608) 1 1)[2]? = some w7state5_1_2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w7state5_1_2 : frontier 4 6 w7state5_1_2 = [] := by decide +kernel
theorem closedW7_5_1_2 : cutAt 4 (ownerCutU4W7 24 (1536,4608) 1 1) 2 = false := by
  unfold cutAt
  rw [exact_w7state5_1_2]
  change cutEval 4 w7state5_1_2 = false
  rw [← frontier_correct 4 6,empty_w7state5_1_2]
  rfl
#print axioms closedW7_5_1_2
end ShanDenseSearch
