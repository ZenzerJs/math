import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_2_4_0_3 : CutState := ⟨14,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],3,10⟩
theorem w2437_empty_4_0_2_4_0_3 : frontier 4 1 w2437_state_4_0_2_4_0_3 = [] := by decide +kernel
theorem w2437_closed_4_0_2_4_0_3 : cutEval 4 w2437_state_4_0_2_4_0_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_0_2_4_0_3]
  rfl
#print axioms w2437_closed_4_0_2_4_0_3
end ShanDenseSearch
