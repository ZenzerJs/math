import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s8 : CutState := ⟨17,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s8 : frontier 4 6 w38s8 = [] := by decide +kernel
theorem w38c8 : cutEval 4 w38s8 = false := by
  rw [← frontier_correct 4 6,empty_w38s8]
  rfl
#print axioms w38c8
def w38s11 : CutState := ⟨17,[2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s11 : frontier 4 6 w38s11 = [] := by decide +kernel
theorem w38c11 : cutEval 4 w38s11 = false := by
  rw [← frontier_correct 4 6,empty_w38s11]
  rfl
#print axioms w38c11
def w38s13 : CutState := ⟨17,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s13 : frontier 4 6 w38s13 = [] := by decide +kernel
theorem w38c13 : cutEval 4 w38s13 = false := by
  rw [← frontier_correct 4 6,empty_w38s13]
  rfl
#print axioms w38c13
end ShanDenseSearch
