import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_4_0_4_0_0_2_0
import Fano2437_4_0_4_0_0_2_1
import Fano2437_4_0_4_0_0_2_2
import Fano2437_4_0_4_0_0_2_3
import Fano2437_4_0_4_0_0_2_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_4_0_0_2 : CutState := ⟨14,[8720,4609,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],2,10⟩
theorem w2437_kids_4_0_4_0_0_2 : frontier 4 1 w2437_state_4_0_4_0_0_2 = [w2437_state_4_0_4_0_0_2_0,w2437_state_4_0_4_0_0_2_1,w2437_state_4_0_4_0_0_2_2,w2437_state_4_0_4_0_0_2_3,w2437_state_4_0_4_0_0_2_4] := by decide +kernel
theorem w2437_closed_4_0_4_0_0_2 : cutEval 4 w2437_state_4_0_4_0_0_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_4_0_4_0_0_2]
  simp [w2437_closed_4_0_4_0_0_2_0,w2437_closed_4_0_4_0_0_2_1,w2437_closed_4_0_4_0_0_2_2,w2437_closed_4_0_4_0_0_2_3,w2437_closed_4_0_4_0_0_2_4]
#print axioms w2437_closed_4_0_4_0_0_2
end ShanDenseSearch
