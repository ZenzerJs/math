import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_4_3_3_0 : CutState := ⟨14,[9217,8712,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6176]),(true,[10244]),(false,[145,273,4113]),(false,[161,545,2081,4129]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,8212]),(false,[2084,4132]),(false,[324,8260]),(false,[1104,8272]),(false,[608])],2,10⟩
theorem w2437_empty_5_1_4_3_3_0 : frontier 4 4 w2437_state_5_1_4_3_3_0 = [] := by decide +kernel
theorem w2437_closed_5_1_4_3_3_0 : cutEval 4 w2437_state_5_1_4_3_3_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_4_3_3_0]
  rfl
#print axioms w2437_closed_5_1_4_3_3_0
end ShanDenseSearch
