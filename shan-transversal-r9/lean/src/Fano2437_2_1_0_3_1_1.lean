import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_0_3_1_1 : CutState := ⟨14,[9224,8708,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152]),(true,[10256,10272]),(false,[529,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[530,1042]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_2_1_0_3_1_1 : frontier 4 6 w2437_state_2_1_0_3_1_1 = [] := by decide +kernel
theorem w2437_closed_2_1_0_3_1_1 : cutEval 4 w2437_state_2_1_0_3_1_1 = false := by
  rw [← frontier_correct 4 6,w2437_empty_2_1_0_3_1_1]
  rfl
#print axioms w2437_closed_2_1_0_3_1_1
end ShanDenseSearch
