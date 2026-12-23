import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_2_3_2 : CutState := ⟨14,[9220,8720,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148]),(true,[10242,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,274,1042]),(false,[546,1058,8226]),(false,[322,8258]),(false,[140,4108]),(false,[148,276,2068,4116]),(false,[548]),(false,[196,324,2116,4164]),(false,[2128]),(false,[])],2,10⟩
theorem w2437_empty_5_0_2_2_3_2 : frontier 4 3 w2437_state_5_0_2_2_3_2 = [] := by decide +kernel
theorem w2437_closed_5_0_2_2_3_2 : cutEval 4 w2437_state_5_0_2_2_3_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_5_0_2_2_3_2]
  rfl
#print axioms w2437_closed_5_0_2_2_3_2
end ShanDenseSearch
