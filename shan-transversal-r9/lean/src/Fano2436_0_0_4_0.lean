import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2436_state_0_0_4_0 : CutState := ⟨15,[1537,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4640]),(true,[9218,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(false,[145,4113,8209]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem w2436_frontier_0_0_4_0 : frontier 4 6 w2436_state_0_0_4_0 = [] := by decide +kernel
theorem w2436_closed_0_0_4_0 : cutEval 4 w2436_state_0_0_4_0 = false := by
  rw [← frontier_correct 4 6, w2436_frontier_0_0_4_0]
  rfl
#print axioms w2436_closed_0_0_4_0
end ShanDenseSearch
