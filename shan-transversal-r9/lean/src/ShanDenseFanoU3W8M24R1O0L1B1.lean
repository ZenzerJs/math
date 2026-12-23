import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s96 : CutState := ⟨17,[1568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9224,9232]),(true,[6148,6152,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,352,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s96 : frontier 4 6 w348s96 = [] := by decide +kernel
theorem w348c96 : cutEval 4 w348s96 = false := by
  rw [← frontier_correct 4 6,empty_w348s96]
  rfl
#print axioms w348c96
def w348s94 : CutState := ⟨17,[1544,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s94 : frontier 4 6 w348s94 = [] := by decide +kernel
theorem w348c94 : cutEval 4 w348s94 = false := by
  rw [← frontier_correct 4 6,empty_w348s94]
  rfl
#print axioms w348c94
end ShanDenseSearch
