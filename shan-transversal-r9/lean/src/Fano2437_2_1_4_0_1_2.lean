import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_2_1_4_0_1_2 : CutState := ⟨14,[9224,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10241,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276,2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608,1120])],2,10⟩
theorem w2437_empty_2_1_4_0_1_2 : frontier 4 4 w2437_state_2_1_4_0_1_2 = [] := by decide +kernel
theorem w2437_closed_2_1_4_0_1_2 : cutEval 4 w2437_state_2_1_4_0_1_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_2_1_4_0_1_2]
  rfl
#print axioms w2437_closed_2_1_4_0_1_2
end ShanDenseSearch
