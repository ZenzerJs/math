import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_0_2_1 : CutState := ⟨15,[4616,1552,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6146,6160]),(true,[10244,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,2066,4114]),(false,[162,546,1058,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068,8212]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,2128,4176]),(false,[224,608,1120,4192])],3,10⟩
theorem w2437_empty_7_0_0_2_1 : frontier 4 4 w2437_state_7_0_0_2_1 = [] := by decide +kernel
theorem w2437_closed_7_0_0_2_1 : cutEval 4 w2437_state_7_0_0_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_0_0_2_1]
  rfl
#print axioms w2437_closed_7_0_0_2_1
end ShanDenseSearch
