import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_1_2_2_1_1_3 : CutState := ⟨13,[6176,8708,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,10⟩
theorem w2437_empty_0_1_2_2_1_1_3 : frontier 4 5 w2437_state_0_1_2_2_1_1_3 = [] := by decide +kernel
theorem w2437_closed_0_1_2_2_1_1_3 : cutEval 4 w2437_state_0_1_2_2_1_1_3 = false := by
  rw [← frontier_correct 4 5,w2437_empty_0_1_2_2_1_1_3]
  rfl
#print axioms w2437_closed_0_1_2_2_1_1_3
end ShanDenseSearch
