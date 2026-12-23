import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_2_2_3 : CutState := ⟨14,[9248,8708,2576,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104,8272]),(false,[608,4192])],2,10⟩
theorem w2437_empty_1_1_1_2_2_3 : frontier 4 7 w2437_state_1_1_1_2_2_3 = [] := by decide +kernel
theorem w2437_closed_1_1_1_2_2_3 : cutEval 4 w2437_state_1_1_1_2_2_3 = false := by
  rw [← frontier_correct 4 7,w2437_empty_1_1_1_2_2_3]
  rfl
#print axioms w2437_closed_1_1_1_2_2_3
end ShanDenseSearch
