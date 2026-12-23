import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s33 : CutState := ⟨17,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s33 : frontier 4 6 w38s33 = [] := by decide +kernel
theorem w38c33 : cutEval 4 w38s33 = false := by
  rw [← frontier_correct 4 6,empty_w38s33]
  rfl
#print axioms w38c33
end ShanDenseSearch
