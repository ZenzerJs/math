import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s190 : CutState := ⟨16,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s190 : frontier 4 5 w348s190 = [] := by decide +kernel
theorem w348c190 : cutEval 4 w348s190 = false := by
  rw [← frontier_correct 4 5,empty_w348s190]
  rfl
#print axioms w348c190
def w348s67 : CutState := ⟨16,[4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9218,9220]),(true,[6145,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem w348c67 : cutEval 4 w348s67 = false := by decide +kernel
#print axioms w348c67
end ShanDenseSearch
