import ShanDenseFanoU3W8
import ShanDenseFanoU3W9SnapshotSupport
import ShanDenseFanoU3W8R1O0L4B0
import ShanDenseFanoU3W8R1O0L4B1
import ShanDenseFanoU3W8R1O0L4B2
namespace ShanDenseSearch
def w38s114 : CutState := ⟨18,[8480,2305,7,56,73,896,3200,12416,5376],[(true,[1537,1544,1552,1568]),(true,[4609,4640]),(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],6,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem kids_w38s114 : frontier 4 1 w38s114 = [w38s115,w38s116,w38s117,w38s118,w38s119] := by decide +kernel
theorem w38c114 : cutEval 4 w38s114 = false := by
  rw [← frontier_correct 4 1,kids_w38s114]
  simp [w38c115,w38c116,w38c117,w38c118,w38c119]
set_option maxHeartbeats 0 in
theorem exact_closedW38_1_0_4 : (ownerCutU3W8 25 2560 0 1)[4]? = some w38s114 := by decide +kernel
theorem closedW38_1_0_4 : cutAt 4 (ownerCutU3W8 25 2560 0 1) 4 = false := by
  unfold cutAt
  rw [exact_closedW38_1_0_4]
  exact w38c114
#print axioms closedW38_1_0_4
end ShanDenseSearch
