import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s87 : CutState := ⟨17,[1537,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8708,8712,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s87 : frontier 4 6 w38s87 = [] := by decide +kernel
theorem w38c87 : cutEval 4 w38s87 = false := by
  rw [← frontier_correct 4 6,empty_w38s87]
  rfl
#print axioms w38c87
def w38s89 : CutState := ⟨17,[1552,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712,8736]),(true,[9217,9220,9224,9248]),(true,[6146,6152,6160]),(true,[10244,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[162,546,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s89 : frontier 4 6 w38s89 = [] := by decide +kernel
theorem w38c89 : cutEval 4 w38s89 = false := by
  rw [← frontier_correct 4 6,empty_w38s89]
  rfl
#print axioms w38c89
def w38s88 : CutState := ⟨17,[1544,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610]),(true,[8705,8708,8720,8736]),(true,[9217,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s88 : frontier 4 6 w38s88 = [] := by decide +kernel
theorem w38c88 : cutEval 4 w38s88 = false := by
  rw [← frontier_correct 4 6,empty_w38s88]
  rfl
#print axioms w38c88
def w38s91 : CutState := ⟨17,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s91 : frontier 4 6 w38s91 = [] := by decide +kernel
theorem w38c91 : cutEval 4 w38s91 = false := by
  rw [← frontier_correct 4 6,empty_w38s91]
  rfl
#print axioms w38c91
end ShanDenseSearch
