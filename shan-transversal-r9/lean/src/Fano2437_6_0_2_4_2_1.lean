import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_6_0_2_4_2_1_0
import Fano2437_6_0_2_4_2_1_1
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_2_4_2_1 : CutState := ⟨14,[9220,4612,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,1058]),(false,[]),(false,[140,2060]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_kids_6_0_2_4_2_1 : frontier 4 1 w2437_state_6_0_2_4_2_1 = [w2437_state_6_0_2_4_2_1_0,w2437_state_6_0_2_4_2_1_1] := by decide +kernel
theorem w2437_closed_6_0_2_4_2_1 : cutEval 4 w2437_state_6_0_2_4_2_1 = false := by
  rw [← frontier_correct 4 1,w2437_kids_6_0_2_4_2_1]
  simp [w2437_closed_6_0_2_4_2_1_0,w2437_closed_6_0_2_4_2_1_1]
#print axioms w2437_closed_6_0_2_4_2_1
end ShanDenseSearch
