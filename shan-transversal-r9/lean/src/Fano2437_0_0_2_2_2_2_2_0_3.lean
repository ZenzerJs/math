import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_2_2_2_0_3 : CutState := ⟨11,[10242,6176,8720,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,1034,4106]),(false,[146,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_empty_0_0_2_2_2_2_2_0_3 : frontier 4 2 w2437_state_0_0_2_2_2_2_2_0_3 = [] := by decide +kernel
theorem w2437_closed_0_0_2_2_2_2_2_0_3 : cutEval 4 w2437_state_0_0_2_2_2_2_2_0_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_0_0_2_2_2_2_2_0_3]
  rfl
#print axioms w2437_closed_0_0_2_2_2_2_2_0_3
end ShanDenseSearch
