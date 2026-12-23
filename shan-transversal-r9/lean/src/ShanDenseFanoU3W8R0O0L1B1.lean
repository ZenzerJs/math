import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s12 : CutState := ⟨17,[2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s12 : frontier 4 6 w38s12 = [] := by decide +kernel
theorem w38c12 : cutEval 4 w38s12 = false := by
  rw [← frontier_correct 4 6,empty_w38s12]
  rfl
#print axioms w38c12
def w38s9 : CutState := ⟨17,[2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s9 : frontier 4 6 w38s9 = [] := by decide +kernel
theorem w38c9 : cutEval 4 w38s9 = false := by
  rw [← frontier_correct 4 6,empty_w38s9]
  rfl
#print axioms w38c9
def w38s10 : CutState := ⟨17,[2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s10 : frontier 4 6 w38s10 = [] := by decide +kernel
theorem w38c10 : cutEval 4 w38s10 = false := by
  rw [← frontier_correct 4 6,empty_w38s10]
  rfl
#print axioms w38c10
end ShanDenseSearch
