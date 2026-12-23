import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_0_0_2_2 : CutState := ⟨14,[8712,4640,2561,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160]),(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,2084,8228]),(false,[2116]),(false,[592,1104]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_0_1_0_0_2_2 : frontier 4 2 w2437_state_0_1_0_0_2_2 = [] := by decide +kernel
theorem w2437_closed_0_1_0_0_2_2 : cutEval 4 w2437_state_0_1_0_0_2_2 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_1_0_0_2_2]
  rfl
#print axioms w2437_closed_0_1_0_0_2_2
end ShanDenseSearch
