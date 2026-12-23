import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_2_3_2_3_0_0 : CutState := ⟨11,[145,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[336,1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r5_1_2_3_2_3_0_0 : frontier 4 3 f2436_state_r5_1_2_3_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_0 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_2_3_2_3_0_0]
  rfl
def f2436_state_r5_1_2_3_2_3_0_1 : CutState := ⟨11,[273,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[2084,4132]),(false,[324,2116]),(false,[208,1104,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r5_1_2_3_2_3_0_1 : frontier 4 3 f2436_state_r5_1_2_3_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_1 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_2_3_2_3_0_1]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2_0 : CutState := ⟨10,[161,1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[336,8272]),(false,[2144])],0,9⟩
theorem f2436_children_r5_1_2_3_2_3_0_2_0 : frontier 4 2 f2436_state_r5_1_2_3_2_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2_0 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_1_2_3_2_3_0_2_0]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2_1 : CutState := ⟨10,[289,1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[138,522]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[208,336,8272]),(false,[2144])],0,9⟩
theorem f2436_children_r5_1_2_3_2_3_0_2_1 : frontier 4 3 f2436_state_r5_1_2_3_2_3_0_2_1 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2_1 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_2_3_2_3_0_2_1]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2_2 : CutState := ⟨10,[545,1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[138,522,1034,4106]),(false,[8210]),(false,[]),(false,[8258]),(false,[140,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[208,336,8272]),(false,[2144])],0,9⟩
theorem f2436_children_r5_1_2_3_2_3_0_2_2 : frontier 4 2 f2436_state_r5_1_2_3_2_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2_2 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_1_2_3_2_3_0_2_2]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2_3 : CutState := ⟨10,[4129,1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084]),(false,[324,2116]),(false,[8272]),(false,[2144])],0,9⟩
theorem f2436_children_r5_1_2_3_2_3_0_2_3 : frontier 4 3 f2436_state_r5_1_2_3_2_3_0_2_3 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2_3 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_2_3_2_3_0_2_3]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2_4 : CutState := ⟨10,[1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[208,336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r5_1_2_3_2_3_0_2_4 : frontier 4 2 f2436_state_r5_1_2_3_2_3_0_2_4 = [] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2_4 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r5_1_2_3_2_3_0_2_4]
  rfl
def f2436_state_r5_1_2_3_2_3_0_2 : CutState := ⟨11,[1041,10241,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[208,336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r5_1_2_3_2_3_0_2 : frontier 4 1 f2436_state_r5_1_2_3_2_3_0_2 = [f2436_state_r5_1_2_3_2_3_0_2_0, f2436_state_r5_1_2_3_2_3_0_2_1, f2436_state_r5_1_2_3_2_3_0_2_2, f2436_state_r5_1_2_3_2_3_0_2_3, f2436_state_r5_1_2_3_2_3_0_2_4] := by decide +kernel
theorem f2436_done_r5_1_2_3_2_3_0_2 : cutEval 4 f2436_state_r5_1_2_3_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_2_3_2_3_0_2]
  simp [f2436_done_r5_1_2_3_2_3_0_2_0, f2436_done_r5_1_2_3_2_3_0_2_1, f2436_done_r5_1_2_3_2_3_0_2_2, f2436_done_r5_1_2_3_2_3_0_2_3, f2436_done_r5_1_2_3_2_3_0_2_4]
end ShanDenseSearch
