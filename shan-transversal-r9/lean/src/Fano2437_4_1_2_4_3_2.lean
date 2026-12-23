import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_4_3_2 : CutState := ⟨14,[8708,4616,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6145,6148,6160]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,292,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[224,1120])],2,10⟩
theorem w2437_empty_4_1_2_4_3_2 : frontier 4 7 w2437_state_4_1_2_4_3_2 = [] := by decide +kernel
theorem w2437_closed_4_1_2_4_3_2 : cutEval 4 w2437_state_4_1_2_4_3_2 = false := by
  rw [← frontier_correct 4 7,w2437_empty_4_1_2_4_3_2]
  rfl
#print axioms w2437_closed_4_1_2_4_3_2
end ShanDenseSearch
