import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R0O0L4B0
import ShanDenseFanoU3W8M24R0O0L4B1
import ShanDenseFanoU3W8M24R0O0L4B2
import ShanDenseFanoU3W8M24R0O0L4B3
import ShanDenseFanoU3W8M24R0O0L4B4
namespace ShanDenseSearch
def w348s39 : CutState := ⟨17,[2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s39 : frontier 4 1 w348s39 = [w348s158,w348s159,w348s160] := by decide +kernel
theorem w348c39 : cutEval 4 w348s39 = false := by
  rw [← frontier_correct 4 1,kids_w348s39]
  simp [w348c158,w348c159,w348c160]
def w348s40 : CutState := ⟨17,[2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s40 : frontier 4 1 w348s40 = [w348s161,w348s162,w348s163] := by decide +kernel
theorem w348c40 : cutEval 4 w348s40 = false := by
  rw [← frontier_correct 4 1,kids_w348s40]
  simp [w348c161,w348c162,w348c163]
def w348s42 : CutState := ⟨17,[2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8712]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s42 : frontier 4 1 w348s42 = [w348s164,w348s165,w348s166] := by decide +kernel
theorem w348c42 : cutEval 4 w348s42 = false := by
  rw [← frontier_correct 4 1,kids_w348s42]
  simp [w348c164,w348c165,w348c166]
def w348s38 : CutState := ⟨18,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s38 : frontier 4 1 w348s38 = [w348s39,w348s40,w348s41,w348s42,w348s43,w348s44] := by decide +kernel
theorem w348c38 : cutEval 4 w348s38 = false := by
  rw [← frontier_correct 4 1,kids_w348s38]
  simp [w348c39,w348c40,w348c41,w348c42,w348c43,w348c44]
set_option maxHeartbeats 0 in
theorem exact_closedW348_0_0_4 : (ownerCutU3W8 24 1536 0 1)[4]? = some w348s38 := by decide +kernel
theorem closedW348_0_0_4 : cutAt 4 (ownerCutU3W8 24 1536 0 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW348_0_0_4]
  exact w348c38
#print axioms closedW348_0_0_4
end ShanDenseSearch
