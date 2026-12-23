import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_2_4_3 : CutState := ⟨15,[8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6145,6148,6152,6160]),(true,[10241,10244]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[1120,8288])],3,10⟩
theorem w2437_empty_5_1_2_4_3 : frontier 4 4 w2437_state_5_1_2_4_3 = [] := by decide +kernel
theorem w2437_closed_5_1_2_4_3 : cutEval 4 w2437_state_5_1_2_4_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_2_4_3]
  rfl
#print axioms w2437_closed_5_1_2_4_3
end ShanDenseSearch
