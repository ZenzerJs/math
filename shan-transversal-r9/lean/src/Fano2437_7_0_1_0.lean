import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_7_0_1_0_0
import Fano2437_7_0_1_0_1
import Fano2437_7_0_1_0_2
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_1_0 : CutState := ⟨16,[1537,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,10⟩
theorem w2437_kids_7_0_1_0 : frontier 4 1 w2437_state_7_0_1_0 = [w2437_state_7_0_1_0_0,w2437_state_7_0_1_0_1,w2437_state_7_0_1_0_2] := by decide +kernel
theorem w2437_closed_7_0_1_0 : cutEval 4 w2437_state_7_0_1_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_7_0_1_0]
  simp [w2437_closed_7_0_1_0_0,w2437_closed_7_0_1_0_1,w2437_closed_7_0_1_0_2]
#print axioms w2437_closed_7_0_1_0
end ShanDenseSearch
