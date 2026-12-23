import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s169 : CutState := ⟨16,[4624,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8736]),(true,[9218,9224,9232]),(true,[6145,6152,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[4132]),(false,[196,324,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s169 : frontier 4 5 w348s169 = [] := by decide +kernel
theorem w348c169 : cutEval 4 w348s169 = false := by
  rw [← frontier_correct 4 5,empty_w348s169]
  rfl
#print axioms w348c169
def w348s170 : CutState := ⟨16,[4640,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720]),(true,[9218,9224,9248]),(true,[6145,6152,6160]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[4116]),(false,[164,292,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s170 : frontier 4 5 w348s170 = [] := by decide +kernel
theorem w348c170 : cutEval 4 w348s170 = false := by
  rw [← frontier_correct 4 5,empty_w348s170]
  rfl
#print axioms w348c170
end ShanDenseSearch
