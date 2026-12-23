import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s149 : CutState := ⟨16,[4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s149 : frontier 4 5 w348s149 = [] := by decide +kernel
theorem w348c149 : cutEval 4 w348s149 = false := by
  rw [← frontier_correct 4 5,empty_w348s149]
  rfl
#print axioms w348c149
def w348s156 : CutState := ⟨16,[4624,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s156 : frontier 4 5 w348s156 = [] := by decide +kernel
theorem w348c156 : cutEval 4 w348s156 = false := by
  rw [← frontier_correct 4 5,empty_w348s156]
  rfl
#print axioms w348c156
end ShanDenseSearch
