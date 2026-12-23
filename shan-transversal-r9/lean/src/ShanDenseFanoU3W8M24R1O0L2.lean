import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O0L2B0
import ShanDenseFanoU3W8M24R1O0L2B1
import ShanDenseFanoU3W8M24R1O0L2B2
import ShanDenseFanoU3W8M24R1O0L2B3
import ShanDenseFanoU3W8M24R1O0L2B4
namespace ShanDenseSearch
def w348s101 : CutState := ⟨16,[4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],4,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s101 : frontier 4 1 w348s101 = [w348s194,w348s195,w348s196,w348s197,w348s198] := by decide +kernel
theorem w348c101 : cutEval 4 w348s101 = false := by
  rw [← frontier_correct 4 1,kids_w348s101]
  simp [w348c194,w348c195,w348c196,w348c197,w348c198]
def w348s100 : CutState := ⟨17,[1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104,8272]),(false,[224,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s100 : frontier 4 1 w348s100 = [w348s101,w348s102,w348s103,w348s104] := by decide +kernel
theorem w348c100 : cutEval 4 w348s100 = false := by
  rw [← frontier_correct 4 1,kids_w348s100]
  simp [w348c101,w348c102,w348c103,w348c104]
def w348s105 : CutState := ⟨17,[1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,548,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,2128,8272]),(false,[1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s105 : frontier 4 1 w348s105 = [w348s199,w348s200,w348s201,w348s202,w348s203] := by decide +kernel
theorem w348c105 : cutEval 4 w348s105 = false := by
  rw [← frontier_correct 4 1,kids_w348s105]
  simp [w348c199,w348c200,w348c201,w348c202,w348c203]
def w348s106 : CutState := ⟨17,[1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114,8210]),(false,[162,290,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s106 : frontier 4 1 w348s106 = [w348s204,w348s205,w348s206,w348s207,w348s208] := by decide +kernel
theorem w348c106 : cutEval 4 w348s106 = false := by
  rw [← frontier_correct 4 1,kids_w348s106]
  simp [w348c204,w348c205,w348c206,w348c207,w348c208]
def w348s98 : CutState := ⟨18,[8456,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4609,4610,4612,4616]),(true,[8705,8706,8708,8720,8736]),(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s98 : frontier 4 1 w348s98 = [w348s99,w348s100,w348s105,w348s106,w348s107] := by decide +kernel
theorem w348c98 : cutEval 4 w348s98 = false := by
  rw [← frontier_correct 4 1,kids_w348s98]
  simp [w348c99,w348c100,w348c105,w348c106,w348c107]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_0_2 : (ownerCutU3W8 24 2560 0 1)[2]? = some w348s98 := by decide +kernel
theorem closedW348_1_0_2 : cutAt 4 (ownerCutU3W8 24 2560 0 1) 2 = false := by
  unfold cutAt
  rw [exact_closedW348_1_0_2]
  exact w348c98
#print axioms closedW348_1_0_2
end ShanDenseSearch
