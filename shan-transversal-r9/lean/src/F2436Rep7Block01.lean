import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_0_1_1_0_0 : CutState := ⟨12,[6152,9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_0_1_1_0_0 : frontier 4 2 f2436_state_r7_0_0_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_0_0 : cutEval 4 f2436_state_r7_0_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_0_1_1_0_0]
  rfl
def f2436_state_r7_0_0_1_1_0_1 : CutState := ⟨12,[6160,9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[530]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[292]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_0_1_1_0_1 : frontier 4 5 f2436_state_r7_0_0_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_0_1 : cutEval 4 f2436_state_r7_0_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_1_1_0_1]
  rfl
def f2436_state_r7_0_0_1_1_0_2 : CutState := ⟨12,[6176,9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[276]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[608,1120,8288])],0,11⟩
theorem f2436_children_r7_0_0_1_1_0_2 : frontier 4 5 f2436_state_r7_0_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_0_2 : cutEval 4 f2436_state_r7_0_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_1_1_0_2]
  rfl
def f2436_state_r7_0_0_1_1_0_3 : CutState := ⟨12,[9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_1_0_3 : frontier 4 1 f2436_state_r7_0_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_0_3 : cutEval 4 f2436_state_r7_0_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_1_0_3]
  rfl
def f2436_state_r7_0_0_1_1_0 : CutState := ⟨13,[9217,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_1_0 : frontier 4 1 f2436_state_r7_0_0_1_1_0 = [f2436_state_r7_0_0_1_1_0_0, f2436_state_r7_0_0_1_1_0_1, f2436_state_r7_0_0_1_1_0_2, f2436_state_r7_0_0_1_1_0_3] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_0 : cutEval 4 f2436_state_r7_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_1_1_0]
  simp [f2436_done_r7_0_0_1_1_0_0, f2436_done_r7_0_0_1_1_0_1, f2436_done_r7_0_0_1_1_0_2, f2436_done_r7_0_0_1_1_0_3]
def f2436_state_r7_0_0_1_1_1 : CutState := ⟨13,[9220,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_1_1 : frontier 4 4 f2436_state_r7_0_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_1 : cutEval 4 f2436_state_r7_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_0_1_1_1]
  rfl
def f2436_state_r7_0_0_1_1_2 : CutState := ⟨13,[9232,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058,4106]),(false,[530,2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r7_0_0_1_1_2 : frontier 4 2 f2436_state_r7_0_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_2 : cutEval 4 f2436_state_r7_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_0_1_1_2]
  rfl
def f2436_state_r7_0_0_1_1_3 : CutState := ⟨13,[9248,8712,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058,4106]),(false,[530]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292]),(false,[196,324,8260]),(false,[592,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_0_1_1_3 : frontier 4 2 f2436_state_r7_0_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_1_3 : cutEval 4 f2436_state_r7_0_0_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_0_1_1_3]
  rfl
end ShanDenseSearch
