import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_1536_0_0_0_0_0
import Fano2428_1536_0_0_0_0_1
import Fano2428_1536_0_0_0_0_2
import Fano2428_1536_0_0_0_0_3
import Fano2428_1536_0_0_0_0_4
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_1536_0_0_0_0 : CutState := ⟨19,[4616,2562,8450,2305,7,56,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[137,1033,8201]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[]),(false,[138,1034]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[2116]),(false,[200,328,1096,2120,8264]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],4,10⟩
theorem w2428_kids_1536_0_0_0_0 : frontier 4 1 w2428_state_1536_0_0_0_0 = [w2428_state_1536_0_0_0_0_0,w2428_state_1536_0_0_0_0_1,w2428_state_1536_0_0_0_0_2,w2428_state_1536_0_0_0_0_3,w2428_state_1536_0_0_0_0_4] := by decide +kernel
theorem w2428_closed_1536_0_0_0_0 : cutEval 4 w2428_state_1536_0_0_0_0 = false := by
  rw [← frontier_correct 4 1,w2428_kids_1536_0_0_0_0]
  simp [w2428_closed_1536_0_0_0_0_0,w2428_closed_1536_0_0_0_0_1,w2428_closed_1536_0_0_0_0_2,w2428_closed_1536_0_0_0_0_3,w2428_closed_1536_0_0_0_0_4]
#print axioms w2428_closed_1536_0_0_0_0
end ShanDenseSearch
