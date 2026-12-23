import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_0_4_1 : CutState := ⟨15,[4616,2592,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6160]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,10⟩
theorem w2437_empty_6_0_0_4_1 : frontier 4 4 w2437_state_6_0_0_4_1 = [] := by decide +kernel
theorem w2437_closed_6_0_0_4_1 : cutEval 4 w2437_state_6_0_0_4_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_0_4_1]
  rfl
#print axioms w2437_closed_6_0_0_4_1
end ShanDenseSearch
