import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_1_2_0
import Fano2437_7_0_1_2_1
import Fano2437_7_0_1_2_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_1_2 : CutState := ⟨16,[1552,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9248]),(true,[6148,6152,6160]),(true,[10242,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066,8210]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[196,2116,4164]),(false,[208,336,2128,4176,8272]),(false,[224,608,1120,4192,8288])],4,10⟩
theorem w2437_kids_7_0_1_2 : frontier 4 1 w2437_state_7_0_1_2 = [w2437_state_7_0_1_2_0,w2437_state_7_0_1_2_1,w2437_state_7_0_1_2_2] := by decide +kernel
theorem w2437_closed_7_0_1_2 : cutEval 4 w2437_state_7_0_1_2 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_1_2]
  simp [w2437_closed_7_0_1_2_0,w2437_closed_7_0_1_2_1,w2437_closed_7_0_1_2_2]
#print axioms w2437_closed_7_0_1_2
end ShanDenseSearch
