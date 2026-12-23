import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s99 : CutState := ⟨17,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s99 : frontier 4 6 w348s99 = [] := by decide +kernel
theorem w348c99 : cutEval 4 w348s99 = false := by
  rw [← frontier_correct 4 6,empty_w348s99]
  rfl
#print axioms w348c99
def w348s200 : CutState := ⟨16,[4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s200 : frontier 4 5 w348s200 = [] := by decide +kernel
theorem w348c200 : cutEval 4 w348s200 = false := by
  rw [← frontier_correct 4 5,empty_w348s200]
  rfl
#print axioms w348c200
def w348s198 : CutState := ⟨15,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s198 : frontier 4 4 w348s198 = [] := by decide +kernel
theorem w348c198 : cutEval 4 w348s198 = false := by
  rw [← frontier_correct 4 4,empty_w348s198]
  rfl
#print axioms w348c198
def w348s104 : CutState := ⟨16,[1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s104 : frontier 4 5 w348s104 = [] := by decide +kernel
theorem w348c104 : cutEval 4 w348s104 = false := by
  rw [← frontier_correct 4 5,empty_w348s104]
  rfl
#print axioms w348c104
def w348s203 : CutState := ⟨16,[1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s203 : frontier 4 5 w348s203 = [] := by decide +kernel
theorem w348c203 : cutEval 4 w348s203 = false := by
  rw [← frontier_correct 4 5,empty_w348s203]
  rfl
#print axioms w348c203
def w348s208 : CutState := ⟨16,[1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s208 : frontier 4 5 w348s208 = [] := by decide +kernel
theorem w348c208 : cutEval 4 w348s208 = false := by
  rw [← frontier_correct 4 5,empty_w348s208]
  rfl
#print axioms w348c208
def w348s107 : CutState := ⟨17,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s107 : frontier 4 6 w348s107 = [] := by decide +kernel
theorem w348c107 : cutEval 4 w348s107 = false := by
  rw [← frontier_correct 4 6,empty_w348s107]
  rfl
#print axioms w348c107
end ShanDenseSearch
