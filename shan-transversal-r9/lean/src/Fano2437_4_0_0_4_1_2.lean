import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_0_4_1_2 : CutState := ⟨14,[8720,4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6148,6160]),(false,[145,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066,4114]),(false,[1058]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[1120])],2,10⟩
theorem w2437_empty_4_0_0_4_1_2 : frontier 4 3 w2437_state_4_0_0_4_1_2 = [] := by decide +kernel
theorem w2437_closed_4_0_0_4_1_2 : cutEval 4 w2437_state_4_0_0_4_1_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_0_0_4_1_2]
  rfl
#print axioms w2437_closed_4_0_0_4_1_2
end ShanDenseSearch
