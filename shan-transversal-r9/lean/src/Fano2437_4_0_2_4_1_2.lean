import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_2_4_1_2 : CutState := ⟨14,[8720,4610,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[1060]),(false,[2116,4164]),(false,[2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_4_0_2_4_1_2 : frontier 4 3 w2437_state_4_0_2_4_1_2 = [] := by decide +kernel
theorem w2437_closed_4_0_2_4_1_2 : cutEval 4 w2437_state_4_0_2_4_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_2_4_1_2]
  rfl
#print axioms w2437_closed_4_0_2_4_1_2
end ShanDenseSearch
