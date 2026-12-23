import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R0O0L2B0
import ShanDenseFanoU3W8R0O0L2B1
import ShanDenseFanoU3W8R0O0L2B2
import ShanDenseFanoU3W8R0O0L2B3
import ShanDenseFanoU3W8R0O0L2B4
import ShanDenseFanoU3W8R0O0L2B5
namespace ShanDenseSearch
def w38s18 : CutState := ⟨17,[2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s18 : frontier 4 1 w38s18 = [w38s19,w38s20,w38s21,w38s22,w38s23] := by decide +kernel
theorem w38c18 : cutEval 4 w38s18 = false := by
  rw [← frontier_correct 4 1,kids_w38s18]
  simp [w38c19,w38c20,w38c21,w38c22,w38c23]
def w38s24 : CutState := ⟨17,[2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s24 : frontier 4 1 w38s24 = [w38s25,w38s26,w38s27,w38s28,w38s29] := by decide +kernel
theorem w38c24 : cutEval 4 w38s24 = false := by
  rw [← frontier_correct 4 1,kids_w38s24]
  simp [w38c25,w38c26,w38c27,w38c28,w38c29]
def w38s14 : CutState := ⟨18,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s14 : frontier 4 1 w38s14 = [w38s15,w38s16,w38s17,w38s18,w38s24,w38s30] := by decide +kernel
theorem w38c14 : cutEval 4 w38s14 = false := by
  rw [← frontier_correct 4 1,kids_w38s14]
  simp [w38c15,w38c16,w38c17,w38c18,w38c24,w38c30]
set_option maxHeartbeats 0 in
theorem exact_closedW38_0_0_2 : (ownerCutU3W8 25 1536 0 1)[2]? = some w38s14 := by decide +kernel
theorem closedW38_0_0_2 : cutAt 4 (ownerCutU3W8 25 1536 0 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW38_0_0_2]
  exact w38c14
#print axioms closedW38_0_0_2
end ShanDenseSearch
