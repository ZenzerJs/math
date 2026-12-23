import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_0_2_0 : CutState := ⟨14,[9217,8720,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,4106]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_5_0_2_0_2_0 : frontier 4 5 w2437_state_5_0_2_0_2_0 = [] := by decide +kernel
theorem w2437_closed_5_0_2_0_2_0 : cutEval 4 w2437_state_5_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_5_0_2_0_2_0]
  rfl
#print axioms w2437_closed_5_0_2_0_2_0
end ShanDenseSearch
