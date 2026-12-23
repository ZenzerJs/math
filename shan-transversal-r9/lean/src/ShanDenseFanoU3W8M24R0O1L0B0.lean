import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s47 : CutState := ⟨17,[2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s47 : frontier 4 6 w348s47 = [] := by decide +kernel
theorem w348c47 : cutEval 4 w348s47 = false := by
  rw [← frontier_correct 4 6,empty_w348s47]
  rfl
#print axioms w348c47
def w348s172 : CutState := ⟨16,[4609,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9224,9232,9248]),(true,[6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s172 : frontier 4 5 w348s172 = [] := by decide +kernel
theorem w348c172 : cutEval 4 w348s172 = false := by
  rw [← frontier_correct 4 5,empty_w348s172]
  rfl
#print axioms w348c172
def w348s167 : CutState := ⟨16,[4609,2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9218,9224,9232,9248]),(true,[6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,1041,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s167 : frontier 4 5 w348s167 = [] := by decide +kernel
theorem w348c167 : cutEval 4 w348s167 = false := by
  rw [← frontier_correct 4 5,empty_w348s167]
  rfl
#print axioms w348c167
def w348s171 : CutState := ⟨16,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s171 : frontier 4 5 w348s171 = [] := by decide +kernel
theorem w348c171 : cutEval 4 w348s171 = false := by
  rw [← frontier_correct 4 5,empty_w348s171]
  rfl
#print axioms w348c171
def w348s175 : CutState := ⟨16,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s175 : frontier 4 5 w348s175 = [] := by decide +kernel
theorem w348c175 : cutEval 4 w348s175 = false := by
  rw [← frontier_correct 4 5,empty_w348s175]
  rfl
#print axioms w348c175
def w348s179 : CutState := ⟨16,[2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s179 : frontier 4 5 w348s179 = [] := by decide +kernel
theorem w348c179 : cutEval 4 w348s179 = false := by
  rw [← frontier_correct 4 5,empty_w348s179]
  rfl
#print axioms w348c179
end ShanDenseSearch
