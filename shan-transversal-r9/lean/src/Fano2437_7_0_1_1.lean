import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_1_1 : CutState := ⟨16,[1544,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[9217,9218,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],4,10⟩
theorem w2437_empty_7_0_1_1 : frontier 4 5 w2437_state_7_0_1_1 = [] := by decide +kernel
theorem w2437_closed_7_0_1_1 : cutEval 4 w2437_state_7_0_1_1 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_1_1]
  rfl
#print axioms w2437_closed_7_0_1_1
end ShanDenseSearch
