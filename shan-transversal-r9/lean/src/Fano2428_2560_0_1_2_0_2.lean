import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
import Fano2428_2560_0_1_2_0_2_0
import Fano2428_2560_0_1_2_0_2_1
import Fano2428_2560_0_1_2_0_2_2
import Fano2428_2560_0_1_2_0_2_3
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2428_state_2560_0_1_2_0_2 : CutState := ⟨18,[8736,4609,1552,8456,2305,7,56,896,3200,12416,5376],[(true,[9217,9218,9220]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10256]),(false,[137,1033]),(false,[145,8209]),(false,[161,1057]),(false,[193,1089,8257]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[584,1096]),(false,[8272]),(false,[1120])],3,10⟩
theorem w2428_kids_2560_0_1_2_0_2 : frontier 4 1 w2428_state_2560_0_1_2_0_2 = [w2428_state_2560_0_1_2_0_2_0,w2428_state_2560_0_1_2_0_2_1,w2428_state_2560_0_1_2_0_2_2,w2428_state_2560_0_1_2_0_2_3] := by decide +kernel
theorem w2428_closed_2560_0_1_2_0_2 : cutEval 4 w2428_state_2560_0_1_2_0_2 = false := by
  rw [← frontier_correct 4 1,w2428_kids_2560_0_1_2_0_2]
  simp [w2428_closed_2560_0_1_2_0_2_0,w2428_closed_2560_0_1_2_0_2_1,w2428_closed_2560_0_1_2_0_2_2,w2428_closed_2560_0_1_2_0_2_3]
#print axioms w2428_closed_2560_0_1_2_0_2
end ShanDenseSearch
