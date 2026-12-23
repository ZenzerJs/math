import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s209 : CutState := ⟨16,[4609,1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[208,592,1104,4176]),(false,[1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s209 : frontier 4 5 w348s209 = [] := by decide +kernel
theorem w348c209 : cutEval 4 w348s209 = false := by
  rw [← frontier_correct 4 5,empty_w348s209]
  rfl
#print axioms w348c209
end ShanDenseSearch
