import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s2 : CutState := ⟨17,[2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s2 : frontier 4 6 w348s2 = [] := by decide +kernel
theorem w348c2 : cutEval 4 w348s2 = false := by
  rw [← frontier_correct 4 6,empty_w348s2]
  rfl
#print axioms w348c2
def w348s3 : CutState := ⟨17,[2568,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s3 : frontier 4 6 w348s3 = [] := by decide +kernel
theorem w348c3 : cutEval 4 w348s3 = false := by
  rw [← frontier_correct 4 6,empty_w348s3]
  rfl
#print axioms w348c3
def w348s6 : CutState := ⟨17,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s6 : frontier 4 6 w348s6 = [] := by decide +kernel
theorem w348c6 : cutEval 4 w348s6 = false := by
  rw [← frontier_correct 4 6,empty_w348s6]
  rfl
#print axioms w348c6
end ShanDenseSearch
