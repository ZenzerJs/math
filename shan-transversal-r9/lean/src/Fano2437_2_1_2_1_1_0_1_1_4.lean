import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_2_1_1_0_1_1_4 : CutState := ⟨11,[4113,10272,6152,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140]),(false,[2068]),(false,[164,4132]),(false,[]),(false,[336,2128]),(false,[])],0,9⟩
theorem w2437_empty_2_1_2_1_1_0_1_1_4 : frontier 4 1 w2437_state_2_1_2_1_1_0_1_1_4 = [] := by decide +kernel
theorem w2437_closed_2_1_2_1_1_0_1_1_4 : cutEval 4 w2437_state_2_1_2_1_1_0_1_1_4 = false := by
  rw [← frontier_correct 4 1,w2437_empty_2_1_2_1_1_0_1_1_4]
  rfl
#print axioms w2437_closed_2_1_2_1_1_0_1_1_4
end ShanDenseSearch
