import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_0_4_0 : CutState := ⟨15,[4609,2592,8449,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9218,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,1041,2065]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[530,4114]),(false,[162,1058,4130,8226]),(false,[194,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[164,292,4132,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,10⟩
theorem w2437_empty_3_1_0_4_0 : frontier 4 4 w2437_state_3_1_0_4_0 = [] := by decide +kernel
theorem w2437_closed_3_1_0_4_0 : cutEval 4 w2437_state_3_1_0_4_0 = false := by
  rw [← frontier_correct 4 4,w2437_empty_3_1_0_4_0]
  rfl
#print axioms w2437_closed_3_1_0_4_0
end ShanDenseSearch
