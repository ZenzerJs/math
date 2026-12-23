import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O1L0B0
import ShanDenseFanoU3W8M24R0O1L0B1
import ShanDenseFanoU3W8M24R0O1L0B2
import ShanDenseFanoU3W8M24R0O1L0B3
import ShanDenseFanoU3W8M24R0O1L0B4
namespace ShanDenseSearch
def w348s48 : CutState := ⟨17,[2564,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624,4640]),(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[546,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s48 : frontier 4 1 w348s48 = [w348s167,w348s168,w348s169,w348s170,w348s171] := by decide +kernel
theorem w348c48 : cutEval 4 w348s48 = false := by
  rw [← frontier_correct 4 1,kids_w348s48]
  simp [w348c167,w348c168,w348c169,w348c170,w348c171]
def w348s50 : CutState := ⟨17,[2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4640]),(true,[8706,8708,8712,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,8260]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s50 : frontier 4 1 w348s50 = [w348s172,w348s173,w348s174,w348s175] := by decide +kernel
theorem w348c50 : cutEval 4 w348s50 = false := by
  rw [← frontier_correct 4 1,kids_w348s50]
  simp [w348c172,w348c173,w348c174,w348c175]
def w348s51 : CutState := ⟨17,[2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624]),(true,[8706,8708,8712,8720]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s51 : frontier 4 1 w348s51 = [w348s176,w348s177,w348s178,w348s179] := by decide +kernel
theorem w348c51 : cutEval 4 w348s51 = false := by
  rw [← frontier_correct 4 1,kids_w348s51]
  simp [w348c176,w348c177,w348c178,w348c179]
def w348s46 : CutState := ⟨18,[8449,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4616,4624,4640]),(true,[8706,8708,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,2065,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s46 : frontier 4 1 w348s46 = [w348s47,w348s48,w348s49,w348s50,w348s51,w348s52] := by decide +kernel
theorem w348c46 : cutEval 4 w348s46 = false := by
  rw [← frontier_correct 4 1,kids_w348s46]
  simp [w348c47,w348c48,w348c49,w348c50,w348c51,w348c52]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_1_0 : (ownerCutU3W8 24 1536 1 1)[0]? = some w348s46 := by decide +kernel
theorem closedW348_0_1_0 : cutAt 4 (ownerCutU3W8 24 1536 1 1) 0 = false := by
  unfold cutAt
  rw [exact_closedW348_0_1_0]
  exact w348c46
#print axioms closedW348_0_1_0
end ShanDenseSearch
