import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_1_3_3_4 : CutState := ⟨15,[8736,2576,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6145,6148,6152,6176]),(true,[10241,10244,10248]),(false,[145,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[2144])],3,10⟩
theorem w2437_empty_5_1_3_3_4 : frontier 4 4 w2437_state_5_1_3_3_4 = [] := by decide +kernel
theorem w2437_closed_5_1_3_3_4 : cutEval 4 w2437_state_5_1_3_3_4 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_1_3_3_4]
  rfl
#print axioms w2437_closed_5_1_3_3_4
end ShanDenseSearch
