import ShanDenseFanoU4W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w7state1_0_2 : CutState := ⟨14,[2305,7,56,73,82,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[162,290,546,1058,2082,4130,8226]),(false,[140,268,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
theorem exact_w7state1_0_2 : (ownerCutU4W7 24 (4608,8448) 0 1)[2]? = some w7state1_0_2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w7state1_0_2 : frontier 4 6 w7state1_0_2 = [] := by decide +kernel
theorem closedW7_1_0_2 : cutAt 4 (ownerCutU4W7 24 (4608,8448) 0 1) 2 = false := by
  unfold cutAt
  rw [exact_w7state1_0_2]
  change cutEval 4 w7state1_0_2 = false
  rw [← frontier_correct 4 6,empty_w7state1_0_2]
  rfl
#print axioms closedW7_1_0_2
end ShanDenseSearch
