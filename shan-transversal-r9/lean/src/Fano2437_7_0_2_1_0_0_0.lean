import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_1_0_0_0 : CutState := ⟨13,[6152,9217,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145]),(false,[161]),(false,[138]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194]),(false,[140]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196]),(false,[208]),(false,[224])],1,10⟩
theorem w2437_empty_7_0_2_1_0_0_0 : frontier 4 5 w2437_state_7_0_2_1_0_0_0 = [] := by decide +kernel
theorem w2437_closed_7_0_2_1_0_0_0 : cutEval 4 w2437_state_7_0_2_1_0_0_0 = false := by
  rw [← frontier_correct 4 5,w2437_empty_7_0_2_1_0_0_0]
  rfl
#print axioms w2437_closed_7_0_2_1_0_0_0
end ShanDenseSearch
