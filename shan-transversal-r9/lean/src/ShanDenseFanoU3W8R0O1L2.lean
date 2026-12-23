import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O1L2B0
import ShanDenseFanoU3W8R0O1L2B1
import ShanDenseFanoU3W8R0O1L2B2
import ShanDenseFanoU3W8R0O1L2B3
import ShanDenseFanoU3W8R0O1L2B4
namespace ShanDenseSearch
def w38s58 : CutState := ⟨17,[2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s58 : frontier 4 1 w38s58 = [w38s59,w38s60,w38s61,w38s62,w38s63] := by decide +kernel
theorem w38c58 : cutEval 4 w38s58 = false := by
  rw [← frontier_correct 4 1,kids_w38s58]
  simp [w38c59,w38c60,w38c61,w38c62,w38c63]
def w38s64 : CutState := ⟨17,[2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s64 : frontier 4 1 w38s64 = [w38s65,w38s66,w38s67,w38s68,w38s69] := by decide +kernel
theorem w38c64 : cutEval 4 w38s64 = false := by
  rw [← frontier_correct 4 1,kids_w38s64]
  simp [w38c65,w38c66,w38c67,w38c68,w38c69]
def w38s54 : CutState := ⟨18,[8456,2306,7,56,73,896,3200,12416,5376],[(true,[2561,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6152,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s54 : frontier 4 1 w38s54 = [w38s55,w38s56,w38s57,w38s58,w38s64,w38s70] := by decide +kernel
theorem w38c54 : cutEval 4 w38s54 = false := by
  rw [← frontier_correct 4 1,kids_w38s54]
  simp [w38c55,w38c56,w38c57,w38c58,w38c64,w38c70]
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_1_2 : (ownerCutU3W8 25 1536 1 1)[2]? = some w38s54 := by decide +kernel
theorem closedW38_0_1_2 : cutAt 4 (ownerCutU3W8 25 1536 1 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW38_0_1_2]
  exact w38c54
#print axioms closedW38_0_1_2
end ShanDenseSearch
