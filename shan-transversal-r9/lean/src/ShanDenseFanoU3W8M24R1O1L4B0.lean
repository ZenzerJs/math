import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s224 : CutState := ⟨17,[1544,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s224 : frontier 4 6 w348s224 = [] := by decide +kernel
theorem w348c224 : cutEval 4 w348s224 = false := by
  rw [← frontier_correct 4 6,empty_w348s224]
  rfl
#print axioms w348c224
def w348s225 : CutState := ⟨17,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s225 : frontier 4 6 w348s225 = [] := by decide +kernel
theorem w348c225 : cutEval 4 w348s225 = false := by
  rw [← frontier_correct 4 6,empty_w348s225]
  rfl
#print axioms w348c225
end ShanDenseSearch
