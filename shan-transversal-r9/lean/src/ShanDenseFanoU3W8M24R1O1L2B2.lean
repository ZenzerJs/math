import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s129 : CutState := ⟨16,[4609,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s129 : frontier 4 5 w348s129 = [] := by decide +kernel
theorem w348c129 : cutEval 4 w348s129 = false := by
  rw [← frontier_correct 4 5,empty_w348s129]
  rfl
#print axioms w348c129
end ShanDenseSearch
