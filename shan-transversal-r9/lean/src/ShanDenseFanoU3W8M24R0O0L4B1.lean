import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s43 : CutState := ⟨17,[2592,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,1058,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,1060,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s43 : frontier 4 6 w348s43 = [] := by decide +kernel
theorem w348c43 : cutEval 4 w348s43 = false := by
  rw [← frontier_correct 4 6,empty_w348s43]
  rfl
#print axioms w348c43
def w348s159 : CutState := ⟨16,[4640,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[2116,4164]),(false,[208,1104]),(false,[224,1120,2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s159 : frontier 4 5 w348s159 = [] := by decide +kernel
theorem w348c159 : cutEval 4 w348s159 = false := by
  rw [← frontier_correct 4 5,empty_w348s159]
  rfl
#print axioms w348c159
end ShanDenseSearch
