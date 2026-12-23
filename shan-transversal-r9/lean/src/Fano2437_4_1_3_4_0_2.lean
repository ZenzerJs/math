import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_4_1_3_4_0_2 : CutState := ⟨14,[8712,4609,2592,8464,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160]),(false,[145,1041,2065]),(false,[161,289,1057,8225]),(false,[138,1034,4106]),(false,[530,4114]),(false,[162,1058,8226]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[2068,4116]),(false,[164,292,8228]),(false,[2116,4164]),(false,[592]),(false,[1120,8288])],2,10⟩
theorem w2437_empty_4_1_3_4_0_2 : frontier 4 3 w2437_state_4_1_3_4_0_2 = [] := by decide +kernel
theorem w2437_closed_4_1_3_4_0_2 : cutEval 4 w2437_state_4_1_3_4_0_2 = false := by
  rw [← frontier_correct 4 3,w2437_empty_4_1_3_4_0_2]
  rfl
#print axioms w2437_closed_4_1_3_4_0_2
end ShanDenseSearch
