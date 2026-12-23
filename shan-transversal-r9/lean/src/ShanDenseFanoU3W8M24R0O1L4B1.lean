import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s81 : CutState := ⟨17,[2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s81 : frontier 4 6 w348s81 = [] := by decide +kernel
theorem w348c81 : cutEval 4 w348s81 = false := by
  rw [← frontier_correct 4 6,empty_w348s81]
  rfl
#print axioms w348c81
def w348s79 : CutState := ⟨17,[2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4640]),(true,[8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s79 : frontier 4 6 w348s79 = [] := by decide +kernel
theorem w348c79 : cutEval 4 w348s79 = false := by
  rw [← frontier_correct 4 6,empty_w348s79]
  rfl
#print axioms w348c79
end ShanDenseSearch
