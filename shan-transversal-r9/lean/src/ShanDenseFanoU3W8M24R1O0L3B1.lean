import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s111 : CutState := ⟨17,[1552,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,2066,4114]),(false,[162,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[208,2128,4176]),(false,[224,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s111 : frontier 4 6 w348s111 = [] := by decide +kernel
theorem w348c111 : cutEval 4 w348s111 = false := by
  rw [← frontier_correct 4 6,empty_w348s111]
  rfl
#print axioms w348c111
end ShanDenseSearch
