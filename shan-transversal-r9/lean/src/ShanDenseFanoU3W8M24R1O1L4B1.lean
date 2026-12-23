import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s223 : CutState := ⟨17,[1538,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8708,8712,8720]),(true,[9217,9220,9224,9232]),(true,[6145,6152,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,8210]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s223 : frontier 4 6 w348s223 = [] := by decide +kernel
theorem w348c223 : cutEval 4 w348s223 = false := by
  rw [← frontier_correct 4 6,empty_w348s223]
  rfl
#print axioms w348c223
end ShanDenseSearch
