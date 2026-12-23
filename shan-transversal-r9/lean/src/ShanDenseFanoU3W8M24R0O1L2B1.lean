import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s192 : CutState := ⟨16,[4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s192 : frontier 4 5 w348s192 = [] := by decide +kernel
theorem w348c192 : cutEval 4 w348s192 = false := by
  rw [← frontier_correct 4 5,empty_w348s192]
  rfl
#print axioms w348c192
def w348s60 : CutState := ⟨16,[4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem w348c60 : cutEval 4 w348s60 = false := by decide +kernel
#print axioms w348c60
end ShanDenseSearch
