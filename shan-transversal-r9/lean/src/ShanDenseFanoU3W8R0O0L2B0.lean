import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s17r0 : CutState := ⟨16,[4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s17r0 : frontier 4 5 w38s17r0 = [] := by decide +kernel
theorem w38c17r0 : cutEval 4 w38s17r0 = false := by
  rw [← frontier_correct 4 5,empty_w38s17r0]
  rfl
#print axioms w38c17r0
def w38s17r1 : CutState := ⟨16,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s17r1 : frontier 4 5 w38s17r1 = [] := by decide +kernel
theorem w38c17r1 : cutEval 4 w38s17r1 = false := by
  rw [← frontier_correct 4 5,empty_w38s17r1]
  rfl
#print axioms w38c17r1
def w38s17r2 : CutState := ⟨16,[4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s17r2 : frontier 4 5 w38s17r2 = [] := by decide +kernel
theorem w38c17r2 : cutEval 4 w38s17r2 = false := by
  rw [← frontier_correct 4 5,empty_w38s17r2]
  rfl
#print axioms w38c17r2
def w38s17r3 : CutState := ⟨16,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s17r3 : frontier 4 5 w38s17r3 = [] := by decide +kernel
theorem w38c17r3 : cutEval 4 w38s17r3 = false := by
  rw [← frontier_correct 4 5,empty_w38s17r3]
  rfl
#print axioms w38c17r3
def w38s17 : CutState := ⟨17,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s17 : frontier 4 1 w38s17 = [w38s17r0,w38s17r1,w38s17r2,w38s17r3] := by decide +kernel
theorem w38c17 : cutEval 4 w38s17 = false := by
  rw [← frontier_correct 4 1,kids_w38s17]
  simp [w38c17r0,w38c17r1,w38c17r2,w38c17r3]
#print axioms w38c17
def w38s23 : CutState := ⟨16,[2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s23 : frontier 4 5 w38s23 = [] := by decide +kernel
theorem w38c23 : cutEval 4 w38s23 = false := by
  rw [← frontier_correct 4 5,empty_w38s23]
  rfl
#print axioms w38c23
def w38s29 : CutState := ⟨16,[2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s29 : frontier 4 5 w38s29 = [] := by decide +kernel
theorem w38c29 : cutEval 4 w38s29 = false := by
  rw [← frontier_correct 4 5,empty_w38s29]
  rfl
#print axioms w38c29
def w38s30 : CutState := ⟨17,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s30 : frontier 4 6 w38s30 = [] := by decide +kernel
theorem w38c30 : cutEval 4 w38s30 = false := by
  rw [← frontier_correct 4 6,empty_w38s30]
  rfl
#print axioms w38c30
end ShanDenseSearch
