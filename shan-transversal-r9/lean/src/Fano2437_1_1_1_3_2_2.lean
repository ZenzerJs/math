import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_1_1_3_2_2 : CutState := ⟨14,[9232,8708,2592,1544,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10248]),(false,[145,273,529,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,4106,8202]),(false,[530]),(false,[1058,8226]),(false,[578,1090,8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[592,4176]),(false,[224,1120,8288])],2,10⟩
theorem w2437_empty_1_1_1_3_2_2 : frontier 4 7 w2437_state_1_1_1_3_2_2 = [] := by decide +kernel
theorem w2437_closed_1_1_1_3_2_2 : cutEval 4 w2437_state_1_1_1_3_2_2 = false := by
  rw [← frontier_correct 4 7,w2437_empty_1_1_1_3_2_2]
  rfl
#print axioms w2437_closed_1_1_1_3_2_2
end ShanDenseSearch
