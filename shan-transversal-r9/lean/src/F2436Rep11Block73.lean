import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block72
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_3_0_1_3_1 : CutState := ⟨11,[273,9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_3_0_1_3_1 : frontier 4 3 f2436_state_r11_1_2_3_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_3_1 : cutEval 4 f2436_state_r11_1_2_3_0_1_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_3_0_1_3_1]
  rfl
def f2436_state_r11_1_2_3_0_1_3_2 : CutState := ⟨11,[1041,9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_3_0_1_3_2 : frontier 4 5 f2436_state_r11_1_2_3_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_3_2 : cutEval 4 f2436_state_r11_1_2_3_0_1_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_2_3_0_1_3_2]
  rfl
def f2436_state_r11_1_2_3_0_1_3_3 : CutState := ⟨11,[8209,9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104]),(false,[2144])],0,10⟩
theorem f2436_children_r11_1_2_3_0_1_3_3 : frontier 4 4 f2436_state_r11_1_2_3_0_1_3_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_3_3 : cutEval 4 f2436_state_r11_1_2_3_0_1_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_3_0_1_3_3]
  rfl
def f2436_state_r11_1_2_3_0_1_3_4 : CutState := ⟨11,[9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_3_0_1_3_4 : frontier 4 4 f2436_state_r11_1_2_3_0_1_3_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_3_4 : cutEval 4 f2436_state_r11_1_2_3_0_1_3_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_3_0_1_3_4]
  rfl
def f2436_state_r11_1_2_3_0_1_3 : CutState := ⟨12,[9248,8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_3_0_1_3 : frontier 4 1 f2436_state_r11_1_2_3_0_1_3 = [f2436_state_r11_1_2_3_0_1_3_0, f2436_state_r11_1_2_3_0_1_3_1, f2436_state_r11_1_2_3_0_1_3_2, f2436_state_r11_1_2_3_0_1_3_3, f2436_state_r11_1_2_3_0_1_3_4] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_3 : cutEval 4 f2436_state_r11_1_2_3_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_0_1_3]
  simp [f2436_done_r11_1_2_3_0_1_3_0, f2436_done_r11_1_2_3_0_1_3_1, f2436_done_r11_1_2_3_0_1_3_2, f2436_done_r11_1_2_3_0_1_3_3, f2436_done_r11_1_2_3_0_1_3_4]
def f2436_state_r11_1_2_3_0_1_4 : CutState := ⟨12,[8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_3_0_1_4 : frontier 4 1 f2436_state_r11_1_2_3_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1_4 : cutEval 4 f2436_state_r11_1_2_3_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_0_1_4]
  rfl
def f2436_state_r11_1_2_3_0_1 : CutState := ⟨13,[8708,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_3_0_1 : frontier 4 1 f2436_state_r11_1_2_3_0_1 = [f2436_state_r11_1_2_3_0_1_0, f2436_state_r11_1_2_3_0_1_1, f2436_state_r11_1_2_3_0_1_2, f2436_state_r11_1_2_3_0_1_3, f2436_state_r11_1_2_3_0_1_4] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_1 : cutEval 4 f2436_state_r11_1_2_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_3_0_1]
  simp [f2436_done_r11_1_2_3_0_1_0, f2436_done_r11_1_2_3_0_1_1, f2436_done_r11_1_2_3_0_1_2, f2436_done_r11_1_2_3_0_1_3, f2436_done_r11_1_2_3_0_1_4]
def f2436_state_r11_1_2_3_0_2 : CutState := ⟨13,[8736,4609,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[4130]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_3_0_2 : frontier 4 6 f2436_state_r11_1_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_3_0_2 : cutEval 4 f2436_state_r11_1_2_3_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r11_1_2_3_0_2]
  rfl
end ShanDenseSearch
