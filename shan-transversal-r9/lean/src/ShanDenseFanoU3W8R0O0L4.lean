import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O0L4B0
import ShanDenseFanoU3W8R0O0L4B1
import ShanDenseFanoU3W8R0O0L4B2
import ShanDenseFanoU3W8R0O0L4B3
import ShanDenseFanoU3W8R0O0L4B4
namespace ShanDenseSearch
def w38s38 : CutState := ⟨18,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s38 : frontier 4 1 w38s38 = [w38s39,w38s40,w38s41,w38s42,w38s43,w38s44] := by decide +kernel
theorem w38c38 : cutEval 4 w38s38 = false := by
  rw [← frontier_correct 4 1,kids_w38s38]
  simp [w38c39,w38c40,w38c41,w38c42,w38c43,w38c44]
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_0_4 : (ownerCutU3W8 25 1536 0 1)[4]? = some w38s38 := by decide +kernel
theorem closedW38_0_0_4 : cutAt 4 (ownerCutU3W8 25 1536 0 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW38_0_0_4]
  exact w38c38
#print axioms closedW38_0_0_4
end ShanDenseSearch
