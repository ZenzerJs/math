import ShanDenseFanoU2W8
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2528_state_2560_0_0_0_1_2 : CutState := ⟨18,[8736,4616,1537,8450,2305,7,56,896,3200,12416,5376],[(true,[9220,9224,9232]),(true,[6146,6160,6176]),(true,[10244,10248,10256]),(false,[137,8201]),(false,[145,4113,8209]),(false,[161,4129]),(false,[193,8257]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[194,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,1060,2084,4132]),(false,[]),(false,[1096,8264]),(false,[592,1104]),(false,[224,1120,2144,4192])],3,11⟩
theorem w2528_empty_2560_0_0_0_1_2 : frontier 4 4 w2528_state_2560_0_0_0_1_2 = [] := by decide +kernel
theorem w2528_closed_2560_0_0_0_1_2 : cutEval 4 w2528_state_2560_0_0_0_1_2 = false := by
  rw [← frontier_correct 4 4,w2528_empty_2560_0_0_0_1_2]
  rfl
#print axioms w2528_closed_2560_0_0_0_1_2
end ShanDenseSearch
