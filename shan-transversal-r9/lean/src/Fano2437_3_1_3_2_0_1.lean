import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_3_2_0_1 : CutState := ⟨14,[8708,4609,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10241,10272]),(false,[145,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[1058,8226]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,2068,4116]),(false,[164,292,2084]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,10⟩
theorem w2437_empty_3_1_3_2_0_1 : frontier 4 3 w2437_state_3_1_3_2_0_1 = [] := by decide +kernel
theorem w2437_closed_3_1_3_2_0_1 : cutEval 4 w2437_state_3_1_3_2_0_1 = false := by
  rw [← frontier_correct 4 3,w2437_empty_3_1_3_2_0_1]
  rfl
#print axioms w2437_closed_3_1_3_2_0_1
end ShanDenseSearch
