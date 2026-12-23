import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O1L0B0
import ShanDenseFanoU3W8M24R1O1L0B1
namespace ShanDenseSearch
def w348s122 : CutState := ⟨17,[1538,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8708,8712,8720,8736]),(true,[9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,4106,8202]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s122 : frontier 4 1 w348s122 = [w348s215,w348s216,w348s217,w348s218,w348s219] := by decide +kernel
theorem w348c122 : cutEval 4 w348s122 = false := by
  rw [← frontier_correct 4 1,kids_w348s122]
  simp [w348c215,w348c216,w348c217,w348c218,w348c219]
def w348s121 : CutState := ⟨18,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[1538,1544]),(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s121 : frontier 4 1 w348s121 = [w348s122,w348s123,w348s124] := by decide +kernel
theorem w348c121 : cutEval 4 w348s121 = false := by
  rw [← frontier_correct 4 1,kids_w348s121]
  simp [w348c122,w348c123,w348c124]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_1_0 : (ownerCutU3W8 24 2560 1 1)[0]? = some w348s121 := by decide +kernel
theorem closedW348_1_1_0 : cutAt 4 (ownerCutU3W8 24 2560 1 1) 0 = false := by
  unfold cutAt
  rw [exact_closedW348_1_1_0]
  exact w348c121
#print axioms closedW348_1_1_0
end ShanDenseSearch
