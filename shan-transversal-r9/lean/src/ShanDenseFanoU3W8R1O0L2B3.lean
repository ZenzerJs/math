import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s99 : CutState := ⟨17,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s99 : frontier 4 6 w38s99 = [] := by decide +kernel
theorem w38c99 : cutEval 4 w38s99 = false := by
  rw [← frontier_correct 4 6,empty_w38s99]
  rfl
#print axioms w38c99
end ShanDenseSearch
