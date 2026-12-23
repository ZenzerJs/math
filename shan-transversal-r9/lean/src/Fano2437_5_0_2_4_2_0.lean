import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_2_4_2_0_0
import Fano2437_5_0_2_4_2_0_1
import Fano2437_5_0_2_4_2_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_2_4_2_0 : CutState := ⟨14,[9217,8708,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160]),(true,[10242,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,1060,4132]),(false,[196,324]),(false,[2128]),(false,[224,352,1120,8288])],2,10⟩
theorem w2437_kids_5_0_2_4_2_0 : frontier 4 1 w2437_state_5_0_2_4_2_0 = [w2437_state_5_0_2_4_2_0_0,w2437_state_5_0_2_4_2_0_1,w2437_state_5_0_2_4_2_0_2] := by decide +kernel
theorem w2437_closed_5_0_2_4_2_0 : cutEval 4 w2437_state_5_0_2_4_2_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_2_4_2_0]
  simp [w2437_closed_5_0_2_4_2_0_0,w2437_closed_5_0_2_4_2_0_1,w2437_closed_5_0_2_4_2_0_2]
#print axioms w2437_closed_5_0_2_4_2_0
end ShanDenseSearch
