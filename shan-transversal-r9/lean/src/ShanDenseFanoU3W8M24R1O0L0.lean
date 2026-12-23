import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O0L0B0
import ShanDenseFanoU3W8M24R1O0L0B1
namespace ShanDenseSearch
def w348s86 : CutState := ⟨18,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4610,4616]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s86 : frontier 4 1 w348s86 = [w348s87,w348s88,w348s89,w348s90,w348s91] := by decide +kernel
theorem w348c86 : cutEval 4 w348s86 = false := by
  rw [← frontier_correct 4 1,kids_w348s86]
  simp [w348c87,w348c88,w348c89,w348c90,w348c91]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_0_0 : (ownerCutU3W8 24 2560 0 1)[0]? = some w348s86 := by decide +kernel
theorem closedW348_1_0_0 : cutAt 4 (ownerCutU3W8 24 2560 0 1) 0 = false := by
  unfold cutAt
  rw [exact_closedW348_1_0_0]
  exact w348c86
#print axioms closedW348_1_0_0
end ShanDenseSearch
