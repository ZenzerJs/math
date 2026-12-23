import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s139 : CutState := ⟨16,[4616,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s139 : frontier 4 5 w348s139 = [] := by decide +kernel
theorem w348c139 : cutEval 4 w348s139 = false := by
  rw [← frontier_correct 4 5,empty_w348s139]
  rfl
#print axioms w348c139
def w348s143 : CutState := ⟨16,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s143 : frontier 4 5 w348s143 = [] := by decide +kernel
theorem w348c143 : cutEval 4 w348s143 = false := by
  rw [← frontier_correct 4 5,empty_w348s143]
  rfl
#print axioms w348c143
def w348s142 : CutState := ⟨16,[4610,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s142 : frontier 4 5 w348s142 = [] := by decide +kernel
theorem w348c142 : cutEval 4 w348s142 = false := by
  rw [← frontier_correct 4 5,empty_w348s142]
  rfl
#print axioms w348c142
end ShanDenseSearch
