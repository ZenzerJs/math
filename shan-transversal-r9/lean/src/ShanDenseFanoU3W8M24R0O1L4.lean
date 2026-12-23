import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O1L4B0
import ShanDenseFanoU3W8M24R0O1L4B1
import ShanDenseFanoU3W8M24R0O1L4B2
namespace ShanDenseSearch
def w348s78 : CutState := ⟨18,[8480,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s78 : frontier 4 1 w348s78 = [w348s79,w348s80,w348s81,w348s82,w348s83,w348s84] := by decide +kernel
theorem w348c78 : cutEval 4 w348s78 = false := by
  rw [← frontier_correct 4 1,kids_w348s78]
  simp [w348c79,w348c80,w348c81,w348c82,w348c83,w348c84]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_1_4 : (ownerCutU3W8 24 1536 1 1)[4]? = some w348s78 := by decide +kernel
theorem closedW348_0_1_4 : cutAt 4 (ownerCutU3W8 24 1536 1 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW348_0_1_4]
  exact w348c78
#print axioms closedW348_0_1_4
end ShanDenseSearch
