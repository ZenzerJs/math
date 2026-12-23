import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s117 : CutState := ⟨17,[1552,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224]),(true,[6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,8210]),(false,[162,546,1058,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,548,1060,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,8272]),(false,[224,608,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s117 : frontier 4 6 w348s117 = [] := by decide +kernel
theorem w348c117 : cutEval 4 w348s117 = false := by
  rw [← frontier_correct 4 6,empty_w348s117]
  rfl
#print axioms w348c117
def w348s214 : CutState := ⟨16,[1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s214 : frontier 4 5 w348s214 = [] := by decide +kernel
theorem w348c214 : cutEval 4 w348s214 = false := by
  rw [← frontier_correct 4 5,empty_w348s214]
  rfl
#print axioms w348c214
def w348s119 : CutState := ⟨17,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s119 : frontier 4 6 w348s119 = [] := by decide +kernel
theorem w348c119 : cutEval 4 w348s119 = false := by
  rw [← frontier_correct 4 6,empty_w348s119]
  rfl
#print axioms w348c119
end ShanDenseSearch
