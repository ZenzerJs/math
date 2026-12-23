import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s49 : CutState := ⟨17,[2568,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624,4640]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem w348c49 : cutEval 4 w348s49 = false := by decide +kernel
#print axioms w348c49
def w348s174 : CutState := ⟨16,[4640,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9218,9224,9248]),(true,[6145,6148,6152]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[4116]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,1104,4176]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s174 : frontier 4 5 w348s174 = [] := by decide +kernel
theorem w348c174 : cutEval 4 w348s174 = false := by
  rw [← frontier_correct 4 5,empty_w348s174]
  rfl
#print axioms w348c174
def w348s52 : CutState := ⟨17,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s52 : frontier 4 6 w348s52 = [] := by decide +kernel
theorem w348c52 : cutEval 4 w348s52 = false := by
  rw [← frontier_correct 4 6,empty_w348s52]
  rfl
#print axioms w348c52
end ShanDenseSearch
