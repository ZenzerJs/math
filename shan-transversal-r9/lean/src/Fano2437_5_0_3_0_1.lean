import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_3_0_1 : CutState := ⟨15,[8708,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[1058,8226]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,10⟩
theorem w2437_empty_5_0_3_0_1 : frontier 4 4 w2437_state_5_0_3_0_1 = [] := by decide +kernel
theorem w2437_closed_5_0_3_0_1 : cutEval 4 w2437_state_5_0_3_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_3_0_1]
  rfl
#print axioms w2437_closed_5_0_3_0_1
end ShanDenseSearch
