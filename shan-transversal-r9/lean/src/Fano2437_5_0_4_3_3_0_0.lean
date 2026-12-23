import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_4_3_3_0_0_0
import Fano2437_5_0_4_3_3_0_0_1
import Fano2437_5_0_4_3_3_0_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_3_3_0_0 : CutState := ⟨13,[6152,9217,8712,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[546,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[548,2084,4132]),(false,[196,324,8260]),(false,[]),(false,[608])],1,10⟩
theorem w2437_kids_5_0_4_3_3_0_0 : frontier 4 1 w2437_state_5_0_4_3_3_0_0 = [w2437_state_5_0_4_3_3_0_0_0,w2437_state_5_0_4_3_3_0_0_1,w2437_state_5_0_4_3_3_0_0_2] := by decide +kernel
theorem w2437_closed_5_0_4_3_3_0_0 : cutEval 4 w2437_state_5_0_4_3_3_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_4_3_3_0_0]
  simp [w2437_closed_5_0_4_3_3_0_0_0,w2437_closed_5_0_4_3_3_0_0_1,w2437_closed_5_0_4_3_3_0_0_2]
#print axioms w2437_closed_5_0_4_3_3_0_0
end ShanDenseSearch
