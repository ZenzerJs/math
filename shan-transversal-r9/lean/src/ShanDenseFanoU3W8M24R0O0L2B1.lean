import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s19 : CutState := ⟨16,[4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s19 : frontier 4 5 w348s19 = [] := by decide +kernel
theorem w348c19 : cutEval 4 w348s19 = false := by
  rw [← frontier_correct 4 5,empty_w348s19]
  rfl
#print axioms w348c19
def w348s25 : CutState := ⟨16,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s25 : frontier 4 5 w348s25 = [] := by decide +kernel
theorem w348c25 : cutEval 4 w348s25 = false := by
  rw [← frontier_correct 4 5,empty_w348s25]
  rfl
#print axioms w348c25
def w348s138 : CutState := ⟨16,[4612,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s138 : frontier 4 5 w348s138 = [] := by decide +kernel
theorem w348c138 : cutEval 4 w348s138 = false := by
  rw [← frontier_correct 4 5,empty_w348s138]
  rfl
#print axioms w348c138
end ShanDenseSearch
