import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_2_4_2_1_0 : CutState := ⟨13,[6152,9220,4612,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,522,1034]),(false,[530]),(false,[162,1058]),(false,[194,578,1090]),(false,[140]),(false,[2068]),(false,[164,292]),(false,[196,324,2116]),(false,[2128]),(false,[224,352])],1,10⟩
theorem w2437_empty_6_1_2_4_2_1_0 : frontier 4 5 w2437_state_6_1_2_4_2_1_0 = [] := by decide +kernel
theorem w2437_closed_6_1_2_4_2_1_0 : cutEval 4 w2437_state_6_1_2_4_2_1_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_6_1_2_4_2_1_0]
  rfl
#print axioms w2437_closed_6_1_2_4_2_1_0
end ShanDenseSearch
