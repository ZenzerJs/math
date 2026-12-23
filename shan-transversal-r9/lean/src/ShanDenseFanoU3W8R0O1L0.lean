import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O1L0B0
import ShanDenseFanoU3W8R0O1L0B1
import ShanDenseFanoU3W8R0O1L0B2
import ShanDenseFanoU3W8R0O1L0B3
import ShanDenseFanoU3W8R0O1L0B4
namespace ShanDenseSearch
def w38s46 : CutState := ⟨18,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s46 : frontier 4 1 w38s46 = [w38s47,w38s48,w38s49,w38s50,w38s51,w38s52] := by decide +kernel
theorem w38c46 : cutEval 4 w38s46 = false := by
  rw [← frontier_correct 4 1,kids_w38s46]
  simp [w38c47,w38c48,w38c49,w38c50,w38c51,w38c52]
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_1_0 : (ownerCutU3W8 25 1536 1 1)[0]? = some w38s46 := by decide +kernel
theorem closedW38_0_1_0 : cutAt 4 (ownerCutU3W8 25 1536 1 1) 0 = false := by
  unfold cutAt
  rw [exact_closedW38_0_1_0]
  exact w38c46
#print axioms closedW38_0_1_0
end ShanDenseSearch
