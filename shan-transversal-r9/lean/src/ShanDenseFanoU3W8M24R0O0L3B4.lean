import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s152 : CutState := ⟨16,[4609,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s152 : frontier 4 5 w348s152 = [] := by decide +kernel
theorem w348c152 : cutEval 4 w348s152 = false := by
  rw [← frontier_correct 4 5,empty_w348s152]
  rfl
#print axioms w348c152
end ShanDenseSearch
