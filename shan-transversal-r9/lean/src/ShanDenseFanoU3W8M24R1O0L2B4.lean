import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s201 : CutState := ⟨16,[4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,546,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s201 : frontier 4 5 w348s201 = [] := by decide +kernel
theorem w348c201 : cutEval 4 w348s201 = false := by
  rw [← frontier_correct 4 5,empty_w348s201]
  rfl
#print axioms w348c201
def w348s205 : CutState := ⟨16,[4610,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9232]),(true,[6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s205 : frontier 4 5 w348s205 = [] := by decide +kernel
theorem w348c205 : cutEval 4 w348s205 = false := by
  rw [← frontier_correct 4 5,empty_w348s205]
  rfl
#print axioms w348c205
def w348s206 : CutState := ⟨16,[4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9220,9232]),(true,[6146,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,1044,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s206 : frontier 4 5 w348s206 = [] := by decide +kernel
theorem w348c206 : cutEval 4 w348s206 = false := by
  rw [← frontier_correct 4 5,empty_w348s206]
  rfl
#print axioms w348c206
def w348s194 : CutState := ⟨15,[8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s194 : frontier 4 4 w348s194 = [] := by decide +kernel
theorem w348c194 : cutEval 4 w348s194 = false := by
  rw [← frontier_correct 4 4,empty_w348s194]
  rfl
#print axioms w348c194
def w348s195 : CutState := ⟨15,[8708,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s195 : frontier 4 4 w348s195 = [] := by decide +kernel
theorem w348c195 : cutEval 4 w348s195 = false := by
  rw [← frontier_correct 4 4,empty_w348s195]
  rfl
#print axioms w348c195
end ShanDenseSearch
