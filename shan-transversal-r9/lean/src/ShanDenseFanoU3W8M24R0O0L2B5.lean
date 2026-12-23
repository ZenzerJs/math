import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s28 : CutState := ⟨16,[4616,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s28 : frontier 4 5 w348s28 = [] := by decide +kernel
theorem w348c28 : cutEval 4 w348s28 = false := by
  rw [← frontier_correct 4 5,empty_w348s28]
  rfl
#print axioms w348c28
def w348s146 : CutState := ⟨16,[4610,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9232,9248]),(true,[6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s146 : frontier 4 5 w348s146 = [] := by decide +kernel
theorem w348c146 : cutEval 4 w348s146 = false := by
  rw [← frontier_correct 4 5,empty_w348s146]
  rfl
#print axioms w348c146
def w348s147 : CutState := ⟨16,[4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s147 : frontier 4 5 w348s147 = [] := by decide +kernel
theorem w348c147 : cutEval 4 w348s147 = false := by
  rw [← frontier_correct 4 5,empty_w348s147]
  rfl
#print axioms w348c147
end ShanDenseSearch
