import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s105r0 : CutState := ⟨16,[4609,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s105r0 : frontier 4 5 w38s105r0 = [] := by decide +kernel
theorem w38c105r0 : cutEval 4 w38s105r0 = false := by
  rw [← frontier_correct 4 5,empty_w38s105r0]
  rfl
#print axioms w38c105r0
def w38s105r1 : CutState := ⟨16,[4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9248]),(true,[6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s105r1 : frontier 4 5 w38s105r1 = [] := by decide +kernel
theorem w38c105r1 : cutEval 4 w38s105r1 = false := by
  rw [← frontier_correct 4 5,empty_w38s105r1]
  rfl
#print axioms w38c105r1
def w38s105r2 : CutState := ⟨16,[4612,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9217,9220,9248]),(true,[6146,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,546,1058,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s105r2 : frontier 4 5 w38s105r2 = [] := by decide +kernel
theorem w38c105r2 : cutEval 4 w38s105r2 = false := by
  rw [← frontier_correct 4 5,empty_w38s105r2]
  rfl
#print axioms w38c105r2
def w38s105r3 : CutState := ⟨16,[4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208]),(false,[1120])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s105r3 : frontier 4 5 w38s105r3 = [] := by decide +kernel
theorem w38c105r3 : cutEval 4 w38s105r3 = false := by
  rw [← frontier_correct 4 5,empty_w38s105r3]
  rfl
#print axioms w38c105r3
def w38s105r4 : CutState := ⟨16,[1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s105r4 : frontier 4 5 w38s105r4 = [] := by decide +kernel
theorem w38c105r4 : cutEval 4 w38s105r4 = false := by
  rw [← frontier_correct 4 5,empty_w38s105r4]
  rfl
#print axioms w38c105r4
def w38s105 : CutState := ⟨17,[1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s105 : frontier 4 1 w38s105 = [w38s105r0,w38s105r1,w38s105r2,w38s105r3,w38s105r4] := by decide +kernel
theorem w38c105 : cutEval 4 w38s105 = false := by
  rw [← frontier_correct 4 1,kids_w38s105]
  simp [w38c105r0,w38c105r1,w38c105r2,w38c105r3,w38c105r4]
#print axioms w38c105
def w38s104 : CutState := ⟨16,[1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s104 : frontier 4 5 w38s104 = [] := by decide +kernel
theorem w38c104 : cutEval 4 w38s104 = false := by
  rw [← frontier_correct 4 5,empty_w38s104]
  rfl
#print axioms w38c104
def w38s107 : CutState := ⟨17,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s107 : frontier 4 6 w38s107 = [] := by decide +kernel
theorem w38c107 : cutEval 4 w38s107 = false := by
  rw [← frontier_correct 4 6,empty_w38s107]
  rfl
#print axioms w38c107
end ShanDenseSearch
