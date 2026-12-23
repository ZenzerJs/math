import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_3_0_0_0_2 : CutState := ⟨12,[10272,6152,9217,4609,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161]),(false,[138,522,1034]),(false,[274,8210]),(false,[546,4130]),(false,[194]),(false,[140,524,1036]),(false,[276,8212]),(false,[548,4132]),(false,[196]),(false,[336]),(false,[])],0,10⟩
theorem w2437_empty_6_0_2_3_0_0_0_2 : frontier 4 4 w2437_state_6_0_2_3_0_0_0_2 = [] := by decide +kernel
theorem w2437_closed_6_0_2_3_0_0_0_2 : cutEval 4 w2437_state_6_0_2_3_0_0_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_2_3_0_0_0_2]
  rfl
#print axioms w2437_closed_6_0_2_3_0_0_0_2
end ShanDenseSearch
