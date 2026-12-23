import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s197 : CutState := ⟨15,[8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,1120])],3,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s197 : frontier 4 4 w348s197 = [] := by decide +kernel
theorem w348c197 : cutEval 4 w348s197 = false := by
  rw [← frontier_correct 4 4,empty_w348s197]
  rfl
#print axioms w348c197
def w348s199 : CutState := ⟨16,[4609,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s199 : frontier 4 5 w348s199 = [] := by decide +kernel
theorem w348c199 : cutEval 4 w348s199 = false := by
  rw [← frontier_correct 4 5,empty_w348s199]
  rfl
#print axioms w348c199
def w348s204 : CutState := ⟨16,[4609,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s204 : frontier 4 5 w348s204 = [] := by decide +kernel
theorem w348c204 : cutEval 4 w348s204 = false := by
  rw [← frontier_correct 4 5,empty_w348s204]
  rfl
#print axioms w348c204
end ShanDenseSearch
