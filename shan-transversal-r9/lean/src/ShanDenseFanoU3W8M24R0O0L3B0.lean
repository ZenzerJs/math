import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s34 : CutState := ⟨17,[2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s34 : frontier 4 6 w348s34 = [] := by decide +kernel
theorem w348c34 : cutEval 4 w348s34 = false := by
  rw [← frontier_correct 4 6,empty_w348s34]
  rfl
#print axioms w348c34
def w348s151 : CutState := ⟨16,[2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s151 : frontier 4 5 w348s151 = [] := by decide +kernel
theorem w348c151 : cutEval 4 w348s151 = false := by
  rw [← frontier_correct 4 5,empty_w348s151]
  rfl
#print axioms w348c151
def w348s154 : CutState := ⟨16,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s154 : frontier 4 5 w348s154 = [] := by decide +kernel
theorem w348c154 : cutEval 4 w348s154 = false := by
  rw [← frontier_correct 4 5,empty_w348s154]
  rfl
#print axioms w348c154
def w348s157 : CutState := ⟨16,[2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s157 : frontier 4 5 w348s157 = [] := by decide +kernel
theorem w348c157 : cutEval 4 w348s157 = false := by
  rw [← frontier_correct 4 5,empty_w348s157]
  rfl
#print axioms w348c157
def w348s37 : CutState := ⟨17,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s37 : frontier 4 6 w348s37 = [] := by decide +kernel
theorem w348c37 : cutEval 4 w348s37 = false := by
  rw [← frontier_correct 4 6,empty_w348s37]
  rfl
#print axioms w348c37
end ShanDenseSearch
