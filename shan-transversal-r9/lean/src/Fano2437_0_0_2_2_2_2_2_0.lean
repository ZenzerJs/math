import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_0_0_2_2_2_2_2_0_0
import Fano2437_0_0_2_2_2_2_2_0_1
import Fano2437_0_0_2_2_2_2_2_0_2
import Fano2437_0_0_2_2_2_2_2_0_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_0_0_2_2_2_2_2_0 : CutState := ⟨12,[10242,6176,8720,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,1034,4106]),(false,[146,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[2128]),(false,[])],0,10⟩
theorem w2437_kids_0_0_2_2_2_2_2_0 : frontier 4 1 w2437_state_0_0_2_2_2_2_2_0 = [w2437_state_0_0_2_2_2_2_2_0_0,w2437_state_0_0_2_2_2_2_2_0_1,w2437_state_0_0_2_2_2_2_2_0_2,w2437_state_0_0_2_2_2_2_2_0_3] := by decide +kernel
theorem w2437_closed_0_0_2_2_2_2_2_0 : cutEval 4 w2437_state_0_0_2_2_2_2_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_0_0_2_2_2_2_2_0]
  simp [w2437_closed_0_0_2_2_2_2_2_0_0,w2437_closed_0_0_2_2_2_2_2_0_1,w2437_closed_0_0_2_2_2_2_2_0_2,w2437_closed_0_0_2_2_2_2_2_0_3]
#print axioms w2437_closed_0_0_2_2_2_2_2_0
end ShanDenseSearch
