import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s21 : CutState := ⟨16,[4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s21 : frontier 4 5 w38s21 = [] := by decide +kernel
theorem w38c21 : cutEval 4 w38s21 = false := by
  rw [← frontier_correct 4 5,empty_w38s21]
  rfl
#print axioms w38c21
def w38s22 : CutState := ⟨16,[4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s22 : frontier 4 5 w38s22 = [] := by decide +kernel
theorem w38c22 : cutEval 4 w38s22 = false := by
  rw [← frontier_correct 4 5,empty_w38s22]
  rfl
#print axioms w38c22
def w38s26 : CutState := ⟨16,[4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s26 : frontier 4 5 w38s26 = [] := by decide +kernel
theorem w38c26 : cutEval 4 w38s26 = false := by
  rw [← frontier_correct 4 5,empty_w38s26]
  rfl
#print axioms w38c26
def w38s27 : CutState := ⟨16,[4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9220,9232,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s27 : frontier 4 5 w38s27 = [] := by decide +kernel
theorem w38c27 : cutEval 4 w38s27 = false := by
  rw [← frontier_correct 4 5,empty_w38s27]
  rfl
#print axioms w38c27
end ShanDenseSearch
