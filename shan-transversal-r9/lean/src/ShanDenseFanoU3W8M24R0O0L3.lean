import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O0L3B0
import ShanDenseFanoU3W8M24R0O0L3B1
import ShanDenseFanoU3W8M24R0O0L3B2
import ShanDenseFanoU3W8M24R0O0L3B3
import ShanDenseFanoU3W8M24R0O0L3B4
namespace ShanDenseSearch
def w348s32 : CutState := ⟨17,[2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s32 : frontier 4 1 w348s32 = [w348s149,w348s150,w348s151] := by decide +kernel
theorem w348c32 : cutEval 4 w348s32 = false := by
  rw [← frontier_correct 4 1,kids_w348s32]
  simp [w348c149,w348c150,w348c151]
def w348s33 : CutState := ⟨17,[2564,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s33 : frontier 4 1 w348s33 = [w348s152,w348s153,w348s154] := by decide +kernel
theorem w348c33 : cutEval 4 w348s33 = false := by
  rw [← frontier_correct 4 1,kids_w348s33]
  simp [w348c152,w348c153,w348c154]
def w348s36 : CutState := ⟨17,[2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s36 : frontier 4 1 w348s36 = [w348s155,w348s156,w348s157] := by decide +kernel
theorem w348c36 : cutEval 4 w348s36 = false := by
  rw [← frontier_correct 4 1,kids_w348s36]
  simp [w348c155,w348c156,w348c157]
def w348s31 : CutState := ⟨18,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s31 : frontier 4 1 w348s31 = [w348s32,w348s33,w348s34,w348s35,w348s36,w348s37] := by decide +kernel
theorem w348c31 : cutEval 4 w348s31 = false := by
  rw [← frontier_correct 4 1,kids_w348s31]
  simp [w348c32,w348c33,w348c34,w348c35,w348c36,w348c37]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_0_3 : (ownerCutU3W8 24 1536 0 1)[3]? = some w348s31 := by decide +kernel
theorem closedW348_0_0_3 : cutAt 4 (ownerCutU3W8 24 1536 0 1) 3 = false := by
  unfold cutAt
  rw [exact_closedW348_0_0_3]
  exact w348c31
#print axioms closedW348_0_0_3
end ShanDenseSearch
