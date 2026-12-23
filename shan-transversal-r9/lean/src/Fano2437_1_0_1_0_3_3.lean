import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_0_3_3 : CutState := ⟨14,[9232,8736,2562,1544,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,4162,8258]),(false,[140,268,2060,4108,8204]),(false,[532]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[224,1120])],2,10⟩
theorem w2437_empty_1_0_1_0_3_3 : frontier 4 2 w2437_state_1_0_1_0_3_3 = [] := by decide +kernel
theorem w2437_closed_1_0_1_0_3_3 : cutEval 4 w2437_state_1_0_1_0_3_3 = false := by
  rw [← frontier_correct 4 2,w2437_empty_1_0_1_0_3_3]
  rfl
#print axioms w2437_closed_1_0_1_0_3_3
end ShanDenseSearch
