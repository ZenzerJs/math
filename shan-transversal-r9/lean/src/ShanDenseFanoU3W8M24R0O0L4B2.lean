import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s164 : CutState := ⟨16,[4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s164 : frontier 4 5 w348s164 = [] := by decide +kernel
theorem w348c164 : cutEval 4 w348s164 = false := by
  rw [← frontier_correct 4 5,empty_w348s164]
  rfl
#print axioms w348c164
def w348s162 : CutState := ⟨16,[4640,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6152,6160]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120,2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s162 : frontier 4 5 w348s162 = [] := by decide +kernel
theorem w348c162 : cutEval 4 w348s162 = false := by
  rw [← frontier_correct 4 5,empty_w348s162]
  rfl
#print axioms w348c162
end ShanDenseSearch
