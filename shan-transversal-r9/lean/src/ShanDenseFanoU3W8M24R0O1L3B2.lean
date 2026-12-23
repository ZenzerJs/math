import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w348s73 : CutState := ⟨17,[2564,8464,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,4116]),(false,[164,292,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w348s73 : frontier 4 6 w348s73 = [] := by decide +kernel
theorem w348c73 : cutEval 4 w348s73 = false := by
  rw [← frontier_correct 4 6,empty_w348s73]
  rfl
#print axioms w348c73
end ShanDenseSearch
