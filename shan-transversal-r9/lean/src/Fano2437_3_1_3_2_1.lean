import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_3_1_3_2_1 : CutState := ⟨15,[4624,2568,8464,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9224]),(true,[10241,10244,10272]),(false,[145,1041,2065]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,2068]),(false,[]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[])],3,10⟩
theorem w2437_empty_3_1_3_2_1 : frontier 4 4 w2437_state_3_1_3_2_1 = [] := by decide +kernel
theorem w2437_closed_3_1_3_2_1 : cutEval 4 w2437_state_3_1_3_2_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_3_1_3_2_1]
  rfl
#print axioms w2437_closed_3_1_3_2_1
end ShanDenseSearch
