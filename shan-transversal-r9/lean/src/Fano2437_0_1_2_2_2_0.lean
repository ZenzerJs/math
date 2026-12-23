import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_2_2_0 : CutState := ⟨14,[8705,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,1090]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[2128]),(false,[2144])],2,10⟩
theorem w2437_empty_0_1_2_2_2_0 : frontier 4 3 w2437_state_0_1_2_2_2_0 = [] := by decide +kernel
theorem w2437_closed_0_1_2_2_2_0 : cutEval 4 w2437_state_0_1_2_2_2_0 = false := by
  rw [← frontier_correct 4 3,w2437_empty_0_1_2_2_2_0]
  rfl
#print axioms w2437_closed_0_1_2_2_2_0
end ShanDenseSearch
