import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s145 : CutState := ⟨16,[4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s145 : frontier 4 5 w348s145 = [] := by decide +kernel
theorem w348c145 : cutEval 4 w348s145 = false := by
  rw [← frontier_correct 4 5,empty_w348s145]
  rfl
#print axioms w348c145
def w348s20 : CutState := ⟨16,[4610,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s20 : frontier 4 5 w348s20 = [] := by decide +kernel
theorem w348c20 : cutEval 4 w348s20 = false := by
  rw [← frontier_correct 4 5,empty_w348s20]
  rfl
#print axioms w348c20
def w348s21 : CutState := ⟨16,[4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s21 : frontier 4 5 w348s21 = [] := by decide +kernel
theorem w348c21 : cutEval 4 w348s21 = false := by
  rw [← frontier_correct 4 5,empty_w348s21]
  rfl
#print axioms w348c21
end ShanDenseSearch
