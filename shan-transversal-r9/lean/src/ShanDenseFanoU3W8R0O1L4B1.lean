import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s79 : CutState := ⟨17,[2561,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4640]),(true,[8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,273,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s79 : frontier 4 6 w38s79 = [] := by decide +kernel
theorem w38c79 : cutEval 4 w38s79 = false := by
  rw [← frontier_correct 4 6,empty_w38s79]
  rfl
#print axioms w38c79
def w38s80 : CutState := ⟨17,[2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s80 : frontier 4 6 w38s80 = [] := by decide +kernel
theorem w38c80 : cutEval 4 w38s80 = false := by
  rw [← frontier_correct 4 6,empty_w38s80]
  rfl
#print axioms w38c80
end ShanDenseSearch
