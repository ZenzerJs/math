import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O0L3B0
import ShanDenseFanoU3W8M24R1O0L3B1
import ShanDenseFanoU3W8M24R1O0L3B2
import ShanDenseFanoU3W8M24R1O0L3B3
namespace ShanDenseSearch
def w348s110 : CutState := ⟨17,[1544,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,4176]),(false,[1120,8288])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s110 : frontier 4 1 w348s110 = [w348s209,w348s210,w348s211] := by decide +kernel
theorem w348c110 : cutEval 4 w348s110 = false := by
  rw [← frontier_correct 4 1,kids_w348s110]
  simp [w348c209,w348c210,w348c211]
def w348s108 : CutState := ⟨18,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4609,4624]),(true,[8705,8706,8708,8712,8736]),(true,[9217,9218,9220,9224,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s108 : frontier 4 1 w348s108 = [w348s109,w348s110,w348s111,w348s112,w348s113] := by decide +kernel
theorem w348c108 : cutEval 4 w348s108 = false := by
  rw [← frontier_correct 4 1,kids_w348s108]
  simp [w348c109,w348c110,w348c111,w348c112,w348c113]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_0_3 : (ownerCutU3W8 24 2560 0 1)[3]? = some w348s108 := by decide +kernel
theorem closedW348_1_0_3 : cutAt 4 (ownerCutU3W8 24 2560 0 1) 3 = false := by
  unfold cutAt
  rw [exact_closedW348_1_0_3]
  exact w348c108
#print axioms closedW348_1_0_3
end ShanDenseSearch
