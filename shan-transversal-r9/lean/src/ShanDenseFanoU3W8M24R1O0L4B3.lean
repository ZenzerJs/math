import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s212 : CutState := ⟨16,[4609,1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,608,1120,4192])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s212 : frontier 4 5 w348s212 = [] := by decide +kernel
theorem w348c212 : cutEval 4 w348s212 = false := by
  rw [← frontier_correct 4 5,empty_w348s212]
  rfl
#print axioms w348c212
end ShanDenseSearch
