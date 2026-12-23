import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_4_4_4 : CutState := ⟨15,[8720,2592,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[1120])],3,10⟩
theorem w2437_empty_5_0_4_4_4 : frontier 4 4 w2437_state_5_0_4_4_4 = [] := by decide +kernel
theorem w2437_closed_5_0_4_4_4 : cutEval 4 w2437_state_5_0_4_4_4 = false := by
  rw [← frontier_correct 4 4,w2437_empty_5_0_4_4_4]
  rfl
#print axioms w2437_closed_5_0_4_4_4
end ShanDenseSearch
