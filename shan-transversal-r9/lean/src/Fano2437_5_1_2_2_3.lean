import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_2_3 : CutState := ⟨15,[8720,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[])],3,10⟩
theorem w2437_empty_5_1_2_2_3 : frontier 4 4 w2437_state_5_1_2_2_3 = [] := by decide +kernel
theorem w2437_closed_5_1_2_2_3 : cutEval 4 w2437_state_5_1_2_2_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_2_2_3]
  rfl
#print axioms w2437_closed_5_1_2_2_3
end ShanDenseSearch
