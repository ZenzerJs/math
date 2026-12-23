import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_1_1_4_1 : CutState := ⟨15,[4616,2592,8452,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6145,6148,6160]),(true,[10241,10248,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,1120,4192])],3,10⟩
theorem w2437_empty_6_1_1_4_1 : frontier 4 4 w2437_state_6_1_1_4_1 = [] := by decide +kernel
theorem w2437_closed_6_1_1_4_1 : cutEval 4 w2437_state_6_1_1_4_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_1_1_4_1]
  rfl
#print axioms w2437_closed_6_1_1_4_1
end ShanDenseSearch
