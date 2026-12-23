import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s60 : CutState := ⟨16,[4610,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s60 : frontier 4 5 w38s60 = [] := by decide +kernel
theorem w38c60 : cutEval 4 w38s60 = false := by
  rw [← frontier_correct 4 5,empty_w38s60]
  rfl
#print axioms w38c60
def w38s66 : CutState := ⟨16,[4610,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s66 : frontier 4 5 w38s66 = [] := by decide +kernel
theorem w38c66 : cutEval 4 w38s66 = false := by
  rw [← frontier_correct 4 5,empty_w38s66]
  rfl
#print axioms w38c66
def w38s59 : CutState := ⟨16,[4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s59 : frontier 4 5 w38s59 = [] := by decide +kernel
theorem w38c59 : cutEval 4 w38s59 = false := by
  rw [← frontier_correct 4 5,empty_w38s59]
  rfl
#print axioms w38c59
end ShanDenseSearch
