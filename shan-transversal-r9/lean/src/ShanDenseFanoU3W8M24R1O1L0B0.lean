import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s123 : CutState := ⟨17,[1544,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624,4640]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s123 : frontier 4 6 w348s123 = [] := by decide +kernel
theorem w348c123 : cutEval 4 w348s123 = false := by
  rw [← frontier_correct 4 6,empty_w348s123]
  rfl
#print axioms w348c123
def w348s215 : CutState := ⟨16,[4609,1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720,8736]),(true,[9224,9232,9248]),(true,[6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s215 : frontier 4 5 w348s215 = [] := by decide +kernel
theorem w348c215 : cutEval 4 w348s215 = false := by
  rw [← frontier_correct 4 5,empty_w348s215]
  rfl
#print axioms w348c215
def w348s219 : CutState := ⟨16,[1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s219 : frontier 4 5 w348s219 = [] := by decide +kernel
theorem w348c219 : cutEval 4 w348s219 = false := by
  rw [← frontier_correct 4 5,empty_w348s219]
  rfl
#print axioms w348c219
def w348s124 : CutState := ⟨17,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s124 : frontier 4 6 w348s124 = [] := by decide +kernel
theorem w348c124 : cutEval 4 w348s124 = false := by
  rw [← frontier_correct 4 6,empty_w348s124]
  rfl
#print axioms w348c124
end ShanDenseSearch
