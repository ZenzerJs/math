import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_2_3_3_3 : CutState := ⟨14,[8736,4616,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6145,6148,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[])],2,10⟩
theorem w2437_empty_4_1_2_3_3_3 : frontier 4 1 w2437_state_4_1_2_3_3_3 = [] := by decide +kernel
theorem w2437_closed_4_1_2_3_3_3 : cutEval 4 w2437_state_4_1_2_3_3_3 = false := by
  rw [← frontier_correct 4 1,w2437_empty_4_1_2_3_3_3]
  rfl
#print axioms w2437_closed_4_1_2_3_3_3
end ShanDenseSearch
