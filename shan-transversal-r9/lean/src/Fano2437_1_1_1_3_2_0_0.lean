import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_3_2_0_0 : CutState := ⟨13,[6145,9217,8708,2592,1544,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,273,529]),(false,[161,289]),(false,[138,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[164,292,4132]),(false,[324]),(false,[592,4176]),(false,[224,1120,4192,8288])],1,10⟩
theorem w2437_empty_1_1_1_3_2_0_0 : frontier 4 5 w2437_state_1_1_1_3_2_0_0 = [] := by decide +kernel
theorem w2437_closed_1_1_1_3_2_0_0 : cutEval 4 w2437_state_1_1_1_3_2_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_1_1_1_3_2_0_0]
  rfl
#print axioms w2437_closed_1_1_1_3_2_0_0
end ShanDenseSearch
