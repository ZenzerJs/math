import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_1_0_2_0_2_0
import Fano2437_5_0_1_0_2_0_2_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_1_0_2_0_2 : CutState := ⟨13,[6176,9217,8720,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,4113]),(false,[161,545]),(false,[138,266,1034,4106,8202]),(false,[274]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[548]),(false,[]),(false,[208,336,2128,4176]),(false,[608,1120,8288])],1,10⟩
theorem w2437_kids_5_0_1_0_2_0_2 : frontier 4 1 w2437_state_5_0_1_0_2_0_2 = [w2437_state_5_0_1_0_2_0_2_0,w2437_state_5_0_1_0_2_0_2_1] := by decide +kernel
theorem w2437_closed_5_0_1_0_2_0_2 : cutEval 4 w2437_state_5_0_1_0_2_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_1_0_2_0_2]
  simp [w2437_closed_5_0_1_0_2_0_2_0,w2437_closed_5_0_1_0_2_0_2_1]
#print axioms w2437_closed_5_0_1_0_2_0_2
end ShanDenseSearch
