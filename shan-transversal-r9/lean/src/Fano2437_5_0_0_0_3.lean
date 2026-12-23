import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_0_3 : CutState := ⟨15,[8720,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[1058]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],3,10⟩
theorem w2437_empty_5_0_0_0_3 : frontier 4 4 w2437_state_5_0_0_0_3 = [] := by decide +kernel
theorem w2437_closed_5_0_0_0_3 : cutEval 4 w2437_state_5_0_0_0_3 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_0_0_3]
  rfl
#print axioms w2437_closed_5_0_0_0_3
end ShanDenseSearch
