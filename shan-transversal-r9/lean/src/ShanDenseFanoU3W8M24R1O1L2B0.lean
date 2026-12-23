import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s130 : CutState := ⟨16,[4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s130 : frontier 4 5 w348s130 = [] := by decide +kernel
theorem w348c130 : cutEval 4 w348s130 = false := by
  rw [← frontier_correct 4 5,empty_w348s130]
  rfl
#print axioms w348c130
def w348s132 : CutState := ⟨16,[1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s132 : frontier 4 5 w348s132 = [] := by decide +kernel
theorem w348c132 : cutEval 4 w348s132 = false := by
  rw [← frontier_correct 4 5,empty_w348s132]
  rfl
#print axioms w348c132
def w348s133 : CutState := ⟨17,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s133 : frontier 4 6 w348s133 = [] := by decide +kernel
theorem w348c133 : cutEval 4 w348s133 = false := by
  rw [← frontier_correct 4 6,empty_w348s133]
  rfl
#print axioms w348c133
end ShanDenseSearch
