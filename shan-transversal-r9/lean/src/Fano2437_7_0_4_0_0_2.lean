import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_4_0_0_2 : CutState := ⟨14,[9224,4640,1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161]),(false,[138,266,522,2058,4106]),(false,[1042]),(false,[162,1058,2082]),(false,[4162]),(false,[140,268,524,2060,4108]),(false,[1044]),(false,[164,1060,2084]),(false,[4164]),(false,[1104]),(false,[224,1120])],2,10⟩
theorem w2437_empty_7_0_4_0_0_2 : frontier 4 3 w2437_state_7_0_4_0_0_2 = [] := by decide +kernel
theorem w2437_closed_7_0_4_0_0_2 : cutEval 4 w2437_state_7_0_4_0_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_7_0_4_0_0_2]
  rfl
#print axioms w2437_closed_7_0_4_0_0_2
end ShanDenseSearch
