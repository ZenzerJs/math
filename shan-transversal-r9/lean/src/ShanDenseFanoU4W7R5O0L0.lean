import ShanDenseFanoU4W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w7state5_0_0 : CutState := ⟨14,[8450,2305,7,56,73,82,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[162,546,1058,2082,4130]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
theorem exact_w7state5_0_0 : (ownerCutU4W7 24 (1536,4608) 0 1)[0]? = some w7state5_0_0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w7state5_0_0 : frontier 4 6 w7state5_0_0 = [] := by decide +kernel
theorem closedW7_5_0_0 : cutAt 4 (ownerCutU4W7 24 (1536,4608) 0 1) 0 = false := by
  unfold cutAt
  rw [exact_w7state5_0_0]
  change cutEval 4 w7state5_0_0 = false
  rw [← frontier_correct 4 6,empty_w7state5_0_0]
  rfl
#print axioms closedW7_5_0_0
end ShanDenseSearch
