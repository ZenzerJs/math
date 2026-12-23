import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
def w38s51 : CutState := ⟨17,[2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4616,4624]),(true,[8706,8708,8712,8720]),(true,[9218,9220,9224,9232,9248]),(true,[6145,6148,6152,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,2065,4113]),(false,[161,1057,4129]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],5,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem empty_w38s51 : frontier 4 6 w38s51 = [] := by decide +kernel
theorem w38c51 : cutEval 4 w38s51 = false := by
  rw [← frontier_correct 4 6,empty_w38s51]
  rfl
#print axioms w38c51
end ShanDenseSearch
