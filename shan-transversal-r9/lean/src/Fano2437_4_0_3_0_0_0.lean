import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_0_3_0_0_0 : CutState := ⟨14,[8708,4609,2562,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[1042]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,10⟩
theorem w2437_empty_4_0_3_0_0_0 : frontier 4 5 w2437_state_4_0_3_0_0_0 = [] := by decide +kernel
theorem w2437_closed_4_0_3_0_0_0 : cutEval 4 w2437_state_4_0_3_0_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_4_0_3_0_0_0]
  rfl
#print axioms w2437_closed_4_0_3_0_0_0
end ShanDenseSearch
