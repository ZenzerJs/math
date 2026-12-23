import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s101r0 : CutState := ⟨15,[8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s101r0 : frontier 4 4 w38s101r0 = [] := by decide +kernel
theorem w38c101r0 : cutEval 4 w38s101r0 = false := by
  rw [← frontier_correct 4 4,empty_w38s101r0]
  rfl
#print axioms w38c101r0
def w38s101r1 : CutState := ⟨15,[8708,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],3,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s101r1 : frontier 4 4 w38s101r1 = [] := by decide +kernel
theorem w38c101r1 : cutEval 4 w38s101r1 = false := by
  rw [← frontier_correct 4 4,empty_w38s101r1]
  rfl
#print axioms w38c101r1
def w38s101r2 : CutState := ⟨15,[8720,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,1104]),(false,[1120,8288])],3,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s101r2 : frontier 4 4 w38s101r2 = [] := by decide +kernel
theorem w38c101r2 : cutEval 4 w38s101r2 = false := by
  rw [← frontier_correct 4 4,empty_w38s101r2]
  rfl
#print axioms w38c101r2
def w38s101r3 : CutState := ⟨15,[8736,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,1120])],3,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s101r3 : frontier 4 4 w38s101r3 = [] := by decide +kernel
theorem w38c101r3 : cutEval 4 w38s101r3 = false := by
  rw [← frontier_correct 4 4,empty_w38s101r3]
  rfl
#print axioms w38c101r3
def w38s101r4 : CutState := ⟨15,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s101r4 : frontier 4 4 w38s101r4 = [] := by decide +kernel
theorem w38c101r4 : cutEval 4 w38s101r4 = false := by
  rw [← frontier_correct 4 4,empty_w38s101r4]
  rfl
#print axioms w38c101r4
def w38s101 : CutState := ⟨16,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s101 : frontier 4 1 w38s101 = [w38s101r0,w38s101r1,w38s101r2,w38s101r3,w38s101r4] := by decide +kernel
theorem w38c101 : cutEval 4 w38s101 = false := by
  rw [← frontier_correct 4 1,kids_w38s101]
  simp [w38c101r0,w38c101r1,w38c101r2,w38c101r3,w38c101r4]
#print axioms w38c101
end ShanDenseSearch
