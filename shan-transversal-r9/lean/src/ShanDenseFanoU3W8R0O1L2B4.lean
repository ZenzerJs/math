import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s65 : CutState := ⟨16,[4609,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s65 : frontier 4 5 w38s65 = [] := by decide +kernel
theorem w38c65 : cutEval 4 w38s65 = false := by
  rw [← frontier_correct 4 5,empty_w38s65]
  rfl
#print axioms w38c65
def w38s67 : CutState := ⟨16,[4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720]),(true,[9218,9220]),(true,[6145,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[224,352,1120,8288])],4,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s67 : frontier 4 5 w38s67 = [] := by decide +kernel
theorem w38c67 : cutEval 4 w38s67 = false := by
  rw [← frontier_correct 4 5,empty_w38s67]
  rfl
#print axioms w38c67
end ShanDenseSearch
