import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O0L3B0
import ShanDenseFanoU3W8R0O0L3B1
import ShanDenseFanoU3W8R0O0L3B2
import ShanDenseFanoU3W8R0O0L3B3
import ShanDenseFanoU3W8R0O0L3B4
namespace ShanDenseSearch
def w38s31 : CutState := ⟨18,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s31 : frontier 4 1 w38s31 = [w38s32,w38s33,w38s34,w38s35,w38s36,w38s37] := by decide +kernel
theorem w38c31 : cutEval 4 w38s31 = false := by
  rw [← frontier_correct 4 1,kids_w38s31]
  simp [w38c32,w38c33,w38c34,w38c35,w38c36,w38c37]
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_0_3 : (ownerCutU3W8 25 1536 0 1)[3]? = some w38s31 := by decide +kernel
theorem closedW38_0_0_3 : cutAt 4 (ownerCutU3W8 25 1536 0 1) 3 = false := by
  unfold cutAt
  rw [exact_closedW38_0_0_3]
  exact w38c31
#print axioms closedW38_0_0_3
end ShanDenseSearch
