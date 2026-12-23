import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_6_0_4_3_0_3_2_0_3 : CutState := ⟨11,[10242,6152,9224,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[546,4130]),(false,[194,4162]),(false,[140,268,524]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[336]),(false,[])],0,10⟩
theorem w2437_empty_6_0_4_3_0_3_2_0_3 : frontier 4 4 w2437_state_6_0_4_3_0_3_2_0_3 = [] := by decide +kernel
theorem w2437_closed_6_0_4_3_0_3_2_0_3 : cutEval 4 w2437_state_6_0_4_3_0_3_2_0_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_6_0_4_3_0_3_2_0_3]
  rfl
#print axioms w2437_closed_6_0_4_3_0_3_2_0_3
end ShanDenseSearch
