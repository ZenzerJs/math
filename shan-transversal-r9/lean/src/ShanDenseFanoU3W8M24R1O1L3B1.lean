import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s220 : CutState := ⟨17,[1538,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8708,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6145,6152,6160]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106,8202]),(false,[146,4114]),(false,[162,8226]),(false,[194,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s220 : frontier 4 6 w348s220 = [] := by decide +kernel
theorem w348c220 : cutEval 4 w348s220 = false := by
  rw [← frontier_correct 4 6,empty_w348s220]
  rfl
#print axioms w348c220
end ShanDenseSearch
