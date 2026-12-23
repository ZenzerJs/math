import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_4_0_1 : CutState := ⟨14,[9220,8705,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[532,2068]),(false,[164,292]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_empty_5_0_3_4_0_1 : frontier 4 3 w2437_state_5_0_3_4_0_1 = [] := by decide +kernel
theorem w2437_closed_5_0_3_4_0_1 : cutEval 4 w2437_state_5_0_3_4_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_3_4_0_1]
  rfl
#print axioms w2437_closed_5_0_3_4_0_1
end ShanDenseSearch
