import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38_1_1_1 : CutState := ⟨18,[8452,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10248,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
set_option maxHeartbeats 0 in
theorem exact_w38_1_1_1 : (ownerCutU3W8 25 2560 1 1)[1]? = some w38_1_1_1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38_1_1_1 : frontier 4 7 w38_1_1_1 = [] := by decide +kernel
theorem closedW38_1_1_1 : cutAt 4 (ownerCutU3W8 25 2560 1 1) 1 = false := by
  unfold cutAt
  rw [exact_w38_1_1_1]
  change cutEval 4 w38_1_1_1 = false
  rw [← frontier_correct 4 7, empty_w38_1_1_1]
  rfl
#print axioms closedW38_1_1_1
end ShanDenseSearch
