import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
import Fano2437_5_0_0_0_0
import Fano2437_5_0_0_0_1
import Fano2437_5_0_0_0_2
import Fano2437_5_0_0_0_3
import Fano2437_5_0_0_0_4
import Fano2437_5_0_0_0_5
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_5_0_0_0 : CutState := ⟨16,[2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,10⟩
theorem w2437_kids_5_0_0_0 : frontier 4 1 w2437_state_5_0_0_0 = [w2437_state_5_0_0_0_0,w2437_state_5_0_0_0_1,w2437_state_5_0_0_0_2,w2437_state_5_0_0_0_3,w2437_state_5_0_0_0_4,w2437_state_5_0_0_0_5] := by decide +kernel
theorem w2437_closed_5_0_0_0 : cutEval 4 w2437_state_5_0_0_0 = false := by
  rw [← frontier_correct 4 1,w2437_kids_5_0_0_0]
  simp [w2437_closed_5_0_0_0_0,w2437_closed_5_0_0_0_1,w2437_closed_5_0_0_0_2,w2437_closed_5_0_0_0_3,w2437_closed_5_0_0_0_4,w2437_closed_5_0_0_0_5]
#print axioms w2437_closed_5_0_0_0
end ShanDenseSearch
