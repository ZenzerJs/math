import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s161 : CutState := ⟨16,[4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s161 : frontier 4 5 w348s161 = [] := by decide +kernel
theorem w348c161 : cutEval 4 w348s161 = false := by
  rw [← frontier_correct 4 5,empty_w348s161]
  rfl
#print axioms w348c161
end ShanDenseSearch
