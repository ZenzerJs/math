import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s183 : CutState := ⟨17,[2576,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s183 : frontier 4 6 w348s183 = [] := by decide +kernel
theorem w348c183 : cutEval 4 w348s183 = false := by
  rw [← frontier_correct 4 6,empty_w348s183]
  rfl
#print axioms w348c183
def w348s184 : CutState := ⟨17,[2592,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s184 : frontier 4 6 w348s184 = [] := by decide +kernel
theorem w348c184 : cutEval 4 w348s184 = false := by
  rw [← frontier_correct 4 6,empty_w348s184]
  rfl
#print axioms w348c184
def w348s182 : CutState := ⟨17,[2568,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s182 : frontier 4 6 w348s182 = [] := by decide +kernel
theorem w348c182 : cutEval 4 w348s182 = false := by
  rw [← frontier_correct 4 6,empty_w348s182]
  rfl
#print axioms w348c182
def w348s185 : CutState := ⟨17,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s185 : frontier 4 6 w348s185 = [] := by decide +kernel
theorem w348c185 : cutEval 4 w348s185 = false := by
  rw [← frontier_correct 4 6,empty_w348s185]
  rfl
#print axioms w348c185
end ShanDenseSearch
