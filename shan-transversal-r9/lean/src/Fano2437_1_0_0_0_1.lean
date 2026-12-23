import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_0_0_1 : CutState := ⟨15,[8712,2562,1537,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,1034,4106]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_1_0_0_0_1 : frontier 4 4 w2437_state_1_0_0_0_1 = [] := by decide +kernel
theorem w2437_closed_1_0_0_0_1 : cutEval 4 w2437_state_1_0_0_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_0_0_1]
  rfl
#print axioms w2437_closed_1_0_0_0_1
end ShanDenseSearch
