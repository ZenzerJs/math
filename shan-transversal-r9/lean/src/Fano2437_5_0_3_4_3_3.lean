import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_4_3_3 : CutState := ⟨14,[9248,8712,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[]),(true,[10242,10244]),(false,[145,529,1041,4113]),(false,[161,4129]),(false,[138,266,1034,2058,4106]),(false,[530]),(false,[162,290]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[164,292]),(false,[196,324,2116,4164,8260]),(false,[592]),(false,[])],2,10⟩
theorem w2437_empty_5_0_3_4_3_3 : frontier 4 1 w2437_state_5_0_3_4_3_3 = [] := by decide +kernel
theorem w2437_closed_5_0_3_4_3_3 : cutEval 4 w2437_state_5_0_3_4_3_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_5_0_3_4_3_3]
  rfl
#print axioms w2437_closed_5_0_3_4_3_3
end ShanDenseSearch
