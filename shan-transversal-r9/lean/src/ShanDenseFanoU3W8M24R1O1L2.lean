import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O1L2B0
import ShanDenseFanoU3W8M24R1O1L2B1
import ShanDenseFanoU3W8M24R1O1L2B2
import ShanDenseFanoU3W8M24R1O1L2B3
namespace ShanDenseSearch
def w348s128 : CutState := ⟨17,[1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s128 : frontier 4 1 w348s128 = [w348s129,w348s130,w348s131,w348s132] := by decide +kernel
theorem w348c128 : cutEval 4 w348s128 = false := by
  rw [← frontier_correct 4 1,kids_w348s128]
  simp [w348c129,w348c130,w348c131,w348c132]
def w348s126 : CutState := ⟨18,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s126 : frontier 4 1 w348s126 = [w348s127,w348s128,w348s133] := by decide +kernel
theorem w348c126 : cutEval 4 w348s126 = false := by
  rw [← frontier_correct 4 1,kids_w348s126]
  simp [w348c127,w348c128,w348c133]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_1_2 : (ownerCutU3W8 24 2560 1 1)[2]? = some w348s126 := by decide +kernel
theorem closedW348_1_1_2 : cutAt 4 (ownerCutU3W8 24 2560 1 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW348_1_1_2]
  exact w348c126
#print axioms closedW348_1_1_2
end ShanDenseSearch
