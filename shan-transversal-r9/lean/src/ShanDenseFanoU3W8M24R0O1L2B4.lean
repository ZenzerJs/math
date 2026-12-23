import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s62 : CutState := ⟨16,[4616,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s62 : frontier 4 5 w348s62 = [] := by decide +kernel
theorem w348c62 : cutEval 4 w348s62 = false := by
  rw [← frontier_correct 4 5,empty_w348s62]
  rfl
#print axioms w348c62
def w348s68 : CutState := ⟨16,[4616,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s68 : frontier 4 5 w348s68 = [] := by decide +kernel
theorem w348c68 : cutEval 4 w348s68 = false := by
  rw [← frontier_correct 4 5,empty_w348s68]
  rfl
#print axioms w348c68
def w348s61 : CutState := ⟨16,[4612,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8736]),(true,[9218,9220]),(true,[6145,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[148,276,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem w348c61 : cutEval 4 w348s61 = false := by decide +kernel
#print axioms w348c61
end ShanDenseSearch
