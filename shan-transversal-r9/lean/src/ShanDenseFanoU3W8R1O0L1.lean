import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O0L1B0
import ShanDenseFanoU3W8R1O0L1B1
namespace ShanDenseSearch
def w38s92 : CutState := ⟨18,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s92 : frontier 4 1 w38s92 = [w38s93,w38s94,w38s95,w38s96,w38s97] := by decide +kernel
theorem w38c92 : cutEval 4 w38s92 = false := by
  rw [← frontier_correct 4 1,kids_w38s92]
  simp [w38c93,w38c94,w38c95,w38c96,w38c97]
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_0_1 : (ownerCutU3W8 25 2560 0 1)[1]? = some w38s92 := by decide +kernel
theorem closedW38_1_0_1 : cutAt 4 (ownerCutU3W8 25 2560 0 1) 1 = false := by
  unfold cutAt
  rw [exact_closedW38_1_0_1]
  exact w38c92
#print axioms closedW38_1_0_1
end ShanDenseSearch
