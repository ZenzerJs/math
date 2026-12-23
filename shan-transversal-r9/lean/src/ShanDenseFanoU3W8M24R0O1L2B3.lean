import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s59 : CutState := ⟨16,[4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s59 : frontier 4 5 w348s59 = [] := by decide +kernel
theorem w348c59 : cutEval 4 w348s59 = false := by
  rw [← frontier_correct 4 5,empty_w348s59]
  rfl
#print axioms w348c59
def w348s65 : CutState := ⟨16,[4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s65 : frontier 4 5 w348s65 = [] := by decide +kernel
theorem w348c65 : cutEval 4 w348s65 = false := by
  rw [← frontier_correct 4 5,empty_w348s65]
  rfl
#print axioms w348c65
def w348s186 : CutState := ⟨16,[4610,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s186 : frontier 4 5 w348s186 = [] := by decide +kernel
theorem w348c186 : cutEval 4 w348s186 = false := by
  rw [← frontier_correct 4 5,empty_w348s186]
  rfl
#print axioms w348c186
end ShanDenseSearch
