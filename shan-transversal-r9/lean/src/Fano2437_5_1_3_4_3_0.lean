import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_4_3_0 : CutState := ⟨14,[9217,8712,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(true,[10244]),(false,[145,529,2065,4113]),(false,[161,289,4129]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[324,8260]),(false,[592]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_5_1_3_4_3_0 : frontier 4 5 w2437_state_5_1_3_4_3_0 = [] := by decide +kernel
theorem w2437_closed_5_1_3_4_3_0 : cutEval 4 w2437_state_5_1_3_4_3_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_5_1_3_4_3_0]
  rfl
#print axioms w2437_closed_5_1_3_4_3_0
end ShanDenseSearch
