import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8M24R1O0L4B0
import ShanDenseFanoU3W8M24R1O0L4B1
import ShanDenseFanoU3W8M24R1O0L4B2
import ShanDenseFanoU3W8M24R1O0L4B3
namespace ShanDenseSearch
def w348s116 : CutState := ⟨17,[1544,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[8705,8706,8708,8720]),(true,[9217,9218,9220,9232]),(true,[6146,6148,6152,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104,8272]),(false,[224,608,1120,4192])],5,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s116 : frontier 4 1 w348s116 = [w348s212,w348s213,w348s214] := by decide +kernel
theorem w348c116 : cutEval 4 w348s116 = false := by
  rw [← frontier_correct 4 1,kids_w348s116]
  simp [w348c212,w348c213,w348c214]
def w348s114 : CutState := ⟨18,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w348s114 : frontier 4 1 w348s114 = [w348s115,w348s116,w348s117,w348s118,w348s119] := by decide +kernel
theorem w348c114 : cutEval 4 w348s114 = false := by
  rw [← frontier_correct 4 1,kids_w348s114]
  simp [w348c115,w348c116,w348c117,w348c118,w348c119]
set_option maxHeartbeats 0 in
theorem exact_closedW348_1_0_4 : (ownerCutU3W8 24 2560 0 1)[4]? = some w348s114 := by decide +kernel
theorem closedW348_1_0_4 : cutAt 4 (ownerCutU3W8 24 2560 0 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW348_1_0_4]
  exact w348c114
#print axioms closedW348_1_0_4
end ShanDenseSearch
