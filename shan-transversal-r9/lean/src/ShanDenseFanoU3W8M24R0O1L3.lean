import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O1L3B0
import ShanDenseFanoU3W8M24R0O1L3B1
import ShanDenseFanoU3W8M24R0O1L3B2
namespace ShanDenseSearch
def w348s71 : CutState := ⟨18,[8464,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10272]),(false,[145,529,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,2068,4116]),(false,[164,292,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s71 : frontier 4 1 w348s71 = [w348s72,w348s73,w348s74,w348s75,w348s76,w348s77] := by decide +kernel
theorem w348c71 : cutEval 4 w348s71 = false := by
  rw [← frontier_correct 4 1,kids_w348s71]
  simp [w348c72,w348c73,w348c74,w348c75,w348c76,w348c77]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_1_3 : (ownerCutU3W8 24 1536 1 1)[3]? = some w348s71 := by decide +kernel
theorem closedW348_0_1_3 : cutAt 4 (ownerCutU3W8 24 1536 1 1) 3 = false := by
  unfold cutAt
  rw [exact_closedW348_0_1_3]
  exact w348c71
#print axioms closedW348_0_1_3
end ShanDenseSearch
