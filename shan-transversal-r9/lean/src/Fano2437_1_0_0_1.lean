import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_1_0_0_1_0
import Fano2437_1_0_0_1_1
import Fano2437_1_0_0_1_2
import Fano2437_1_0_0_1_3
import Fano2437_1_0_0_1_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_0_1 : CutState := ⟨16,[2564,1537,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8712,8720,8736]),(true,[9218,9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,10⟩
theorem w2437_kids_1_0_0_1 : frontier 4 1 w2437_state_1_0_0_1 = [w2437_state_1_0_0_1_0,w2437_state_1_0_0_1_1,w2437_state_1_0_0_1_2,w2437_state_1_0_0_1_3,w2437_state_1_0_0_1_4] := by decide +kernel
theorem w2437_closed_1_0_0_1 : cutEval 4 w2437_state_1_0_0_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_1_0_0_1]
  simp [w2437_closed_1_0_0_1_0,w2437_closed_1_0_0_1_1,w2437_closed_1_0_0_1_2,w2437_closed_1_0_0_1_3,w2437_closed_1_0_0_1_4]
#print axioms w2437_closed_1_0_0_1
end ShanDenseSearch
