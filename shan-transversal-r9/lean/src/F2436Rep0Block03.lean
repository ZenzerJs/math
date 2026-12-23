import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block02
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_0_2_0_1 : CutState := ⟨13,[6160,9217,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,529]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,2082,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[292,2084]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r0_0_0_2_0_1 : frontier 4 7 f2436_state_r0_0_0_2_0_1 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_0_1 : cutEval 4 f2436_state_r0_0_0_2_0_1 = false := by
  rw [← frontier_correct 4 7, f2436_children_r0_0_0_2_0_1]
  rfl
def f2436_state_r0_0_0_2_0_2 : CutState := ⟨13,[6176,9217,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[162,546,1058]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[276,2068]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_2_0_2 : frontier 4 6 f2436_state_r0_0_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_0_2 : cutEval 4 f2436_state_r0_0_0_2_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_0_2_0_2]
  rfl
def f2436_state_r0_0_0_2_0_3 : CutState := ⟨13,[9217,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_2_0_3 : frontier 4 1 f2436_state_r0_0_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_0_3 : cutEval 4 f2436_state_r0_0_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_2_0_3]
  rfl
def f2436_state_r0_0_0_2_0 : CutState := ⟨14,[9217,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_2_0 : frontier 4 1 f2436_state_r0_0_0_2_0 = [f2436_state_r0_0_0_2_0_0, f2436_state_r0_0_0_2_0_1, f2436_state_r0_0_0_2_0_2, f2436_state_r0_0_0_2_0_3] := by decide +kernel
theorem f2436_done_r0_0_0_2_0 : cutEval 4 f2436_state_r0_0_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_2_0]
  simp [f2436_done_r0_0_0_2_0_0, f2436_done_r0_0_0_2_0_1, f2436_done_r0_0_0_2_0_2, f2436_done_r0_0_0_2_0_3]
def f2436_state_r0_0_0_2_1 : CutState := ⟨14,[9220,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,268,2060,4108]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_2_1 : frontier 4 3 f2436_state_r0_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_1 : cutEval 4 f2436_state_r0_0_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_0_2_1]
  rfl
def f2436_state_r0_0_0_2_2 : CutState := ⟨14,[9232,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,530,2066,4114]),(false,[162,546,1058]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,292,1060,8228]),(false,[196,324,2116,8260]),(false,[592]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_2_2 : frontier 4 3 f2436_state_r0_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_2 : cutEval 4 f2436_state_r0_0_0_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_0_2_2]
  rfl
def f2436_state_r0_0_0_2_3 : CutState := ⟨14,[9248,8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r0_0_0_2_3 : frontier 4 3 f2436_state_r0_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_3 : cutEval 4 f2436_state_r0_0_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_0_2_3]
  rfl
def f2436_state_r0_0_0_2_4 : CutState := ⟨14,[8712,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],3,11⟩
theorem f2436_children_r0_0_0_2_4 : frontier 4 1 f2436_state_r0_0_0_2_4 = [] := by decide +kernel
theorem f2436_done_r0_0_0_2_4 : cutEval 4 f2436_state_r0_0_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_2_4]
  rfl
end ShanDenseSearch
