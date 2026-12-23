import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_1_0_1_0_1 : CutState := ⟨15,[8708,2562,1544,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106,8202]),(false,[1042,8210]),(false,[1058,8226]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,592,1104,4176,8272]),(false,[224,608,1120,4192,8288])],3,10⟩
theorem w2437_empty_1_0_1_0_1 : frontier 4 4 w2437_state_1_0_1_0_1 = [] := by decide +kernel
theorem w2437_closed_1_0_1_0_1 : cutEval 4 w2437_state_1_0_1_0_1 = false := by
  rw [← frontier_correct 4 4,w2437_empty_1_0_1_0_1]
  rfl
#print axioms w2437_closed_1_0_1_0_1
end ShanDenseSearch
