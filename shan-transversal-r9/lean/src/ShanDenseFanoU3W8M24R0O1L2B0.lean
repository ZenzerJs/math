import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s57 : CutState := ⟨17,[2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s57 : frontier 4 6 w348s57 = [] := by decide +kernel
theorem w348c57 : cutEval 4 w348s57 = false := by
  rw [← frontier_correct 4 6,empty_w348s57]
  rfl
#print axioms w348c57
def w348s187 : CutState := ⟨16,[4612,2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9218,9220]),(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,1036,2060]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[2116]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem w348c187 : cutEval 4 w348s187 = false := by decide +kernel
#print axioms w348c187
def w348s189 : CutState := ⟨16,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s189 : frontier 4 5 w348s189 = [] := by decide +kernel
theorem w348c189 : cutEval 4 w348s189 = false := by
  rw [← frontier_correct 4 5,empty_w348s189]
  rfl
#print axioms w348c189
end ShanDenseSearch
