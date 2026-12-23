import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O0L2B0
import ShanDenseFanoU3W8M24R0O0L2B1
import ShanDenseFanoU3W8M24R0O0L2B2
import ShanDenseFanoU3W8M24R0O0L2B3
import ShanDenseFanoU3W8M24R0O0L2B4
import ShanDenseFanoU3W8M24R0O0L2B5
namespace ShanDenseSearch
def w348s15 : CutState := ⟨17,[2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s15 : frontier 4 1 w348s15 = [w348s137,w348s138,w348s139,w348s140] := by decide +kernel
theorem w348c15 : cutEval 4 w348s15 = false := by
  rw [← frontier_correct 4 1,kids_w348s15]
  simp [w348c137,w348c138,w348c139,w348c140]
def w348s16 : CutState := ⟨17,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s16 : frontier 4 1 w348s16 = [w348s141,w348s142,w348s143,w348s144] := by decide +kernel
theorem w348c16 : cutEval 4 w348s16 = false := by
  rw [← frontier_correct 4 1,kids_w348s16]
  simp [w348c141,w348c142,w348c143,w348c144]
def w348s17 : CutState := ⟨17,[2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s17 : frontier 4 1 w348s17 = [w348s145,w348s146,w348s147,w348s148] := by decide +kernel
theorem w348c17 : cutEval 4 w348s17 = false := by
  rw [← frontier_correct 4 1,kids_w348s17]
  simp [w348c145,w348c146,w348c147,w348c148]
def w348s18 : CutState := ⟨17,[2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[2144])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s18 : frontier 4 1 w348s18 = [w348s19,w348s20,w348s21,w348s22,w348s23] := by decide +kernel
theorem w348c18 : cutEval 4 w348s18 = false := by
  rw [← frontier_correct 4 1,kids_w348s18]
  simp [w348c19,w348c20,w348c21,w348c22,w348c23]
def w348s24 : CutState := ⟨17,[2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s24 : frontier 4 1 w348s24 = [w348s25,w348s26,w348s27,w348s28,w348s29] := by decide +kernel
theorem w348c24 : cutEval 4 w348s24 = false := by
  rw [← frontier_correct 4 1,kids_w348s24]
  simp [w348c25,w348c26,w348c27,w348c28,w348c29]
def w348s14 : CutState := ⟨18,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s14 : frontier 4 1 w348s14 = [w348s15,w348s16,w348s17,w348s18,w348s24,w348s30] := by decide +kernel
theorem w348c14 : cutEval 4 w348s14 = false := by
  rw [← frontier_correct 4 1,kids_w348s14]
  simp [w348c15,w348c16,w348c17,w348c18,w348c24,w348c30]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_0_2 : (ownerCutU3W8 24 1536 0 1)[2]? = some w348s14 := by decide +kernel
theorem closedW348_0_0_2 : cutAt 4 (ownerCutU3W8 24 1536 0 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW348_0_0_2]
  exact w348c14
#print axioms closedW348_0_0_2
end ShanDenseSearch
