import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O1L2B0
import ShanDenseFanoU3W8M24R0O1L2B1
import ShanDenseFanoU3W8M24R0O1L2B2
import ShanDenseFanoU3W8M24R0O1L2B3
import ShanDenseFanoU3W8M24R0O1L2B4
import ShanDenseFanoU3W8M24R0O1L2B5
namespace ShanDenseSearch
def w348s55 : CutState := ⟨17,[2561,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s55 : frontier 4 1 w348s55 = [w348s186,w348s187,w348s188,w348s189] := by decide +kernel
theorem w348c55 : cutEval 4 w348s55 = false := by
  rw [← frontier_correct 4 1,kids_w348s55]
  simp [w348c186,w348c187,w348c188,w348c189]
def w348s56 : CutState := ⟨17,[2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s56 : frontier 4 1 w348s56 = [w348s190,w348s191,w348s192,w348s193] := by decide +kernel
theorem w348c56 : cutEval 4 w348s56 = false := by
  rw [← frontier_correct 4 1,kids_w348s56]
  simp [w348c190,w348c191,w348c192,w348c193]
def w348s58 : CutState := ⟨17,[2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s58 : frontier 4 1 w348s58 = [w348s59,w348s60,w348s61,w348s62,w348s63] := by decide +kernel
theorem w348c58 : cutEval 4 w348s58 = false := by
  rw [← frontier_correct 4 1,kids_w348s58]
  simp [w348c59,w348c60,w348c61,w348c62,w348c63]
def w348s64 : CutState := ⟨17,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s64 : frontier 4 1 w348s64 = [w348s65,w348s66,w348s67,w348s68,w348s69] := by decide +kernel
theorem w348c64 : cutEval 4 w348s64 = false := by
  rw [← frontier_correct 4 1,kids_w348s64]
  simp [w348c65,w348c66,w348c67,w348c68,w348c69]
def w348s54 : CutState := ⟨18,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s54 : frontier 4 1 w348s54 = [w348s55,w348s56,w348s57,w348s58,w348s64,w348s70] := by decide +kernel
theorem w348c54 : cutEval 4 w348s54 = false := by
  rw [← frontier_correct 4 1,kids_w348s54]
  simp [w348c55,w348c56,w348c57,w348c58,w348c64,w348c70]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_1_2 : (ownerCutU3W8 24 1536 1 1)[2]? = some w348s54 := by decide +kernel
theorem closedW348_0_1_2 : cutAt 4 (ownerCutU3W8 24 1536 1 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW348_0_1_2]
  exact w348c54
#print axioms closedW348_0_1_2
end ShanDenseSearch
