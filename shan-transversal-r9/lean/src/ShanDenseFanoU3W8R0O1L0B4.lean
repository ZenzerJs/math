import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s48 : CutState := ⟨17,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s48 : frontier 4 6 w38s48 = [] := by decide +kernel
theorem w38c48 : cutEval 4 w38s48 = false := by
  rw [← frontier_correct 4 6,empty_w38s48]
  rfl
#print axioms w38c48
end ShanDenseSearch
