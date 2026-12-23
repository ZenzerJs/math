import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s216 : CutState := ⟨16,[4616,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,1036,2060,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s216 : frontier 4 5 w348s216 = [] := by decide +kernel
theorem w348c216 : cutEval 4 w348s216 = false := by
  rw [← frontier_correct 4 5,empty_w348s216]
  rfl
#print axioms w348c216
def w348s217 : CutState := ⟨16,[4624,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9224,9232]),(true,[6145,6152,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148]),(false,[4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s217 : frontier 4 5 w348s217 = [] := by decide +kernel
theorem w348c217 : cutEval 4 w348s217 = false := by
  rw [← frontier_correct 4 5,empty_w348s217]
  rfl
#print axioms w348c217
def w348s218 : CutState := ⟨16,[4640,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9224,9248]),(true,[6145,6152,6160]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[164]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s218 : frontier 4 5 w348s218 = [] := by decide +kernel
theorem w348c218 : cutEval 4 w348s218 = false := by
  rw [← frontier_correct 4 5,empty_w348s218]
  rfl
#print axioms w348c218
end ShanDenseSearch
