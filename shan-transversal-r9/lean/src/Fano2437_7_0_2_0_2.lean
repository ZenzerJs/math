import ShanDenseFanoU3W7
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def w2437_state_7_0_2_0_2 : CutState := ⟨15,[4616,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],3,10⟩
theorem w2437_empty_7_0_2_0_2 : frontier 4 4 w2437_state_7_0_2_0_2 = [] := by decide +kernel
theorem w2437_closed_7_0_2_0_2 : cutEval 4 w2437_state_7_0_2_0_2 = false := by
  rw [← frontier_correct 4 4,w2437_empty_7_0_2_0_2]
  rfl
#print axioms w2437_closed_7_0_2_0_2
end ShanDenseSearch
