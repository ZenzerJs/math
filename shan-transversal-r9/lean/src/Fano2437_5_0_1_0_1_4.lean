import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_0_1_4 : CutState := ⟨14,[8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_5_0_1_0_1_4 : frontier 4 1 w2437_state_5_0_1_0_1_4 = [] := by decide +kernel
theorem w2437_closed_5_0_1_0_1_4 : cutEval 4 w2437_state_5_0_1_0_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_1_0_1_4]
  rfl
#print axioms w2437_closed_5_0_1_0_1_4
end ShanDenseSearch
