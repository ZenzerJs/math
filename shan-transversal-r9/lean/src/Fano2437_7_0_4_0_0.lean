import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_4_0_0_0
import Fano2437_7_0_4_0_0_1
import Fano2437_7_0_4_0_0_2
import Fano2437_7_0_4_0_0_3
import Fano2437_7_0_4_0_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_0_0 : CutState := ⟨15,[4640,1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,4113,8209]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,1058,2082]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,1060,2084]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120,2144])],3,10⟩
theorem w2437_kids_7_0_4_0_0 : frontier 4 1 w2437_state_7_0_4_0_0 = [w2437_state_7_0_4_0_0_0,w2437_state_7_0_4_0_0_1,w2437_state_7_0_4_0_0_2,w2437_state_7_0_4_0_0_3,w2437_state_7_0_4_0_0_4] := by decide +kernel
theorem w2437_closed_7_0_4_0_0 : cutEval 4 w2437_state_7_0_4_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_4_0_0]
  simp [w2437_closed_7_0_4_0_0_0,w2437_closed_7_0_4_0_0_1,w2437_closed_7_0_4_0_0_2,w2437_closed_7_0_4_0_0_3,w2437_closed_7_0_4_0_0_4]
#print axioms w2437_closed_7_0_4_0_0
end ShanDenseSearch
