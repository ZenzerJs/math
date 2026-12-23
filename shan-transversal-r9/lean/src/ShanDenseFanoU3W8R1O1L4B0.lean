import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s135 : CutState := ⟨18,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s135 : frontier 4 7 w38s135 = [] := by decide +kernel
theorem w38c135 : cutEval 4 w38s135 = false := by
  rw [← frontier_correct 4 7,empty_w38s135]
  rfl
#print axioms w38c135
end ShanDenseSearch
