import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block49
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_4_3_0_2 : CutState := ⟨13,[6176,9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058,4106]),(false,[146,274,2066]),(false,[162,546,1058]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,548,1060]),(false,[196,324,8260]),(false,[]),(false,[608,1120])],1,11⟩
theorem f2436_children_r0_0_4_3_0_2 : frontier 4 2 f2436_state_r0_0_4_3_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_2 : cutEval 4 f2436_state_r0_0_4_3_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_4_3_0_2]
  rfl
def f2436_state_r0_0_4_3_0_3 : CutState := ⟨13,[9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_0_3 : frontier 4 1 f2436_state_r0_0_4_3_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_0_3 : cutEval 4 f2436_state_r0_0_4_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0_3]
  rfl
def f2436_state_r0_0_4_3_0 : CutState := ⟨14,[9217,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_0 : frontier 4 1 f2436_state_r0_0_4_3_0 = [f2436_state_r0_0_4_3_0_0, f2436_state_r0_0_4_3_0_1, f2436_state_r0_0_4_3_0_2, f2436_state_r0_0_4_3_0_3] := by decide +kernel
theorem f2436_done_r0_0_4_3_0 : cutEval 4 f2436_state_r0_0_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_0]
  simp [f2436_done_r0_0_4_3_0_0, f2436_done_r0_0_4_3_0_1, f2436_done_r0_0_4_3_0_2, f2436_done_r0_0_4_3_0_3]
def f2436_state_r0_0_4_3_1_0 : CutState := ⟨13,[6146,9218,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[146,274]),(false,[162,546]),(false,[194,322]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[164]),(false,[324]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r0_0_4_3_1_0 : frontier 4 4 f2436_state_r0_0_4_3_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_1_0 : cutEval 4 f2436_state_r0_0_4_3_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_1_0]
  rfl
def f2436_state_r0_0_4_3_1_1 : CutState := ⟨13,[6152,9218,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[324,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_4_3_1_1 : frontier 4 4 f2436_state_r0_0_4_3_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_1_1 : cutEval 4 f2436_state_r0_0_4_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_1_1]
  rfl
def f2436_state_r0_0_4_3_1_2 : CutState := ⟨13,[9218,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[324,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_1_2 : frontier 4 1 f2436_state_r0_0_4_3_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_1_2 : cutEval 4 f2436_state_r0_0_4_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_1_2]
  rfl
def f2436_state_r0_0_4_3_1 : CutState := ⟨14,[9218,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058,4106]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[324,8260]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_3_1 : frontier 4 1 f2436_state_r0_0_4_3_1 = [f2436_state_r0_0_4_3_1_0, f2436_state_r0_0_4_3_1_1, f2436_state_r0_0_4_3_1_2] := by decide +kernel
theorem f2436_done_r0_0_4_3_1 : cutEval 4 f2436_state_r0_0_4_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_3_1]
  simp [f2436_done_r0_0_4_3_1_0, f2436_done_r0_0_4_3_1_1, f2436_done_r0_0_4_3_1_2]
def f2436_state_r0_0_4_3_2_0 : CutState := ⟨13,[6148,9220,8712,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[274]),(false,[162]),(false,[322]),(false,[140,268]),(false,[148,276]),(false,[164,548]),(false,[196,324]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r0_0_4_3_2_0 : frontier 4 4 f2436_state_r0_0_4_3_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_3_2_0 : cutEval 4 f2436_state_r0_0_4_3_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_3_2_0]
  rfl
end ShanDenseSearch
