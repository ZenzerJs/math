import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s155 : CutState := ⟨16,[4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s155 : frontier 4 5 w348s155 = [] := by decide +kernel
theorem w348c155 : cutEval 4 w348s155 = false := by
  rw [← frontier_correct 4 5,empty_w348s155]
  rfl
#print axioms w348c155
def w348s153 : CutState := ⟨16,[4624,2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6176]),(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[196,324,4164,8260]),(false,[208,1104,2128]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s153 : frontier 4 5 w348s153 = [] := by decide +kernel
theorem w348c153 : cutEval 4 w348s153 = false := by
  rw [← frontier_correct 4 5,empty_w348s153]
  rfl
#print axioms w348c153
end ShanDenseSearch
