import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s16 : CutState := ⟨17,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s16 : frontier 4 6 w38s16 = [] := by decide +kernel
theorem w38c16 : cutEval 4 w38s16 = false := by
  rw [← frontier_correct 4 6,empty_w38s16]
  rfl
#print axioms w38c16
end ShanDenseSearch
