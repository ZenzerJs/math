import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s106r0 : CutState := ⟨16,[4609,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s106r0 : frontier 4 5 w38s106r0 = [] := by decide +kernel
theorem w38c106r0 : cutEval 4 w38s106r0 = false := by
  rw [← frontier_correct 4 5,empty_w38s106r0]
  rfl
#print axioms w38c106r0
def w38s106r1 : CutState := ⟨16,[4610,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9232]),(true,[6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s106r1 : frontier 4 5 w38s106r1 = [] := by decide +kernel
theorem w38c106r1 : cutEval 4 w38s106r1 = false := by
  rw [← frontier_correct 4 5,empty_w38s106r1]
  rfl
#print axioms w38c106r1
def w38s106r2 : CutState := ⟨16,[4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9217,9220,9232]),(true,[6146,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,1044,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s106r2 : frontier 4 5 w38s106r2 = [] := by decide +kernel
theorem w38c106r2 : cutEval 4 w38s106r2 = false := by
  rw [← frontier_correct 4 5,empty_w38s106r2]
  rfl
#print axioms w38c106r2
def w38s106r3 : CutState := ⟨16,[4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[224])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s106r3 : frontier 4 5 w38s106r3 = [] := by decide +kernel
theorem w38c106r3 : cutEval 4 w38s106r3 = false := by
  rw [← frontier_correct 4 5,empty_w38s106r3]
  rfl
#print axioms w38c106r3
def w38s106r4 : CutState := ⟨16,[1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s106r4 : frontier 4 5 w38s106r4 = [] := by decide +kernel
theorem w38c106r4 : cutEval 4 w38s106r4 = false := by
  rw [← frontier_correct 4 5,empty_w38s106r4]
  rfl
#print axioms w38c106r4
def w38s106 : CutState := ⟨17,[1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s106 : frontier 4 1 w38s106 = [w38s106r0,w38s106r1,w38s106r2,w38s106r3,w38s106r4] := by decide +kernel
theorem w38c106 : cutEval 4 w38s106 = false := by
  rw [← frontier_correct 4 1,kids_w38s106]
  simp [w38c106r0,w38c106r1,w38c106r2,w38c106r3,w38c106r4]
#print axioms w38c106
end ShanDenseSearch
