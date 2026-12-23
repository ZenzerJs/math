import ShanDenseFanoU4W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w7state5_1_4 : CutState := ⟨14,[8480,2308,7,56,73,82,896,3200,12416,5376],[(true,[2561,2562,2568,2576,2592]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6146,6152,6160,6176]),(true,[10241,10242,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,2081,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[162,2082,4130]),(false,[140,1036,8204]),(false,[148,1044,8212]),(false,[164,548,1060,4132]),(false,[196,580,1092,4164,8260]),(false,[224,608,1120,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
theorem exact_w7state5_1_4 : (ownerCutU4W7 24 (1536,4608) 1 1)[4]? = some w7state5_1_4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w7state5_1_4 : frontier 4 6 w7state5_1_4 = [] := by decide +kernel
theorem closedW7_5_1_4 : cutAt 4 (ownerCutU4W7 24 (1536,4608) 1 1) 4 = false := by
  unfold cutAt
  rw [exact_w7state5_1_4]
  change cutEval 4 w7state5_1_4 = false
  rw [← frontier_correct 4 6,empty_w7state5_1_4]
  rfl
#print axioms closedW7_5_1_4
end ShanDenseSearch
