import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s202 : CutState := ⟨16,[4616,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208]),(false,[1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s202 : frontier 4 5 w348s202 = [] := by decide +kernel
theorem w348c202 : cutEval 4 w348s202 = false := by
  rw [← frontier_correct 4 5,empty_w348s202]
  rfl
#print axioms w348c202
def w348s207 : CutState := ⟨16,[4616,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[224])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s207 : frontier 4 5 w348s207 = [] := by decide +kernel
theorem w348c207 : cutEval 4 w348s207 = false := by
  rw [← frontier_correct 4 5,empty_w348s207]
  rfl
#print axioms w348c207
def w348s196 : CutState := ⟨15,[8720,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,1104]),(false,[1120,8288])],3,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s196 : frontier 4 4 w348s196 = [] := by decide +kernel
theorem w348c196 : cutEval 4 w348s196 = false := by
  rw [← frontier_correct 4 4,empty_w348s196]
  rfl
#print axioms w348c196
end ShanDenseSearch
