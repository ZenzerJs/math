import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O0L1B0
import ShanDenseFanoU3W8M24R0O0L1B1
import ShanDenseFanoU3W8M24R0O0L1B2
import ShanDenseFanoU3W8M24R0O0L1B3
namespace ShanDenseSearch
def w348s7 : CutState := ⟨18,[8452,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4612,4616]),(true,[8705,8706,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s7 : frontier 4 1 w348s7 = [w348s8,w348s9,w348s10,w348s11,w348s12,w348s13] := by decide +kernel
theorem w348c7 : cutEval 4 w348s7 = false := by
  rw [← frontier_correct 4 1,kids_w348s7]
  simp [w348c8,w348c9,w348c10,w348c11,w348c12,w348c13]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_0_1 : (ownerCutU3W8 24 1536 0 1)[1]? = some w348s7 := by decide +kernel
theorem closedW348_0_0_1 : cutAt 4 (ownerCutU3W8 24 1536 0 1) 1 = false := by
  unfold cutAt
  rw [exact_closedW348_0_0_1]
  exact w348c7
#print axioms closedW348_0_0_1
end ShanDenseSearch
