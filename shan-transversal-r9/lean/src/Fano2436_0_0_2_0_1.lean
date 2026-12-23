import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import Fano2436_0_0_2_0_1_0
import Fano2436_0_0_2_0_1_1
import Fano2436_0_0_2_0_1_2
import Fano2436_0_0_2_0_1_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_2_0_1 : CutState := ⟨14,[4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem w2436_frontier_0_0_2_0_1 : frontier 4 1 w2436_state_0_0_2_0_1 = [w2436_state_0_0_2_0_1_0, w2436_state_0_0_2_0_1_1, w2436_state_0_0_2_0_1_2, w2436_state_0_0_2_0_1_3] := by decide +kernel
theorem w2436_closed_0_0_2_0_1 : cutEval 4 w2436_state_0_0_2_0_1 = false := by
  rw [← frontier_correct 4 1, w2436_frontier_0_0_2_0_1]
  simp [w2436_closed_0_0_2_0_1_0, w2436_closed_0_0_2_0_1_1, w2436_closed_0_0_2_0_1_2, w2436_closed_0_0_2_0_1_3]
#print axioms w2436_closed_0_0_2_0_1
end ShanDenseSearch
