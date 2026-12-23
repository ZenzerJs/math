import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s158 : CutState := ⟨16,[4609,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s158 : frontier 4 5 w348s158 = [] := by decide +kernel
theorem w348c158 : cutEval 4 w348s158 = false := by
  rw [← frontier_correct 4 5,empty_w348s158]
  rfl
#print axioms w348c158
def w348s165 : CutState := ⟨16,[4640,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152]),(true,[10242,10244,10248]),(false,[145,1041,4113,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s165 : frontier 4 5 w348s165 = [] := by decide +kernel
theorem w348c165 : cutEval 4 w348s165 = false := by
  rw [← frontier_correct 4 5,empty_w348s165]
  rfl
#print axioms w348c165
end ShanDenseSearch
