import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s180 : CutState := ⟨17,[2561,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s180 : frontier 4 6 w348s180 = [] := by decide +kernel
theorem w348c180 : cutEval 4 w348s180 = false := by
  rw [← frontier_correct 4 6,empty_w348s180]
  rfl
#print axioms w348c180
def w348s181 : CutState := ⟨17,[2564,8452,2306,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[]),(false,[]),(false,[140,1036,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s181 : frontier 4 6 w348s181 = [] := by decide +kernel
theorem w348c181 : cutEval 4 w348s181 = false := by
  rw [← frontier_correct 4 6,empty_w348s181]
  rfl
#print axioms w348c181
end ShanDenseSearch
