import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block84
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_3_2_3_0_1 : CutState := ⟨11,[273,6145,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_2_3_0_1 : frontier 4 3 f2436_state_r7_1_2_3_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_0_1 : cutEval 4 f2436_state_r7_1_2_3_2_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_3_2_3_0_1]
  rfl
def f2436_state_r7_1_2_3_2_3_0_2 : CutState := ⟨11,[1041,6145,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_2_3_0_2 : frontier 4 4 f2436_state_r7_1_2_3_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_0_2 : cutEval 4 f2436_state_r7_1_2_3_2_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_3_2_3_0_2]
  rfl
def f2436_state_r7_1_2_3_2_3_0_3 : CutState := ⟨11,[8209,6145,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104]),(false,[2144])],0,10⟩
theorem f2436_children_r7_1_2_3_2_3_0_3 : frontier 4 4 f2436_state_r7_1_2_3_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_0_3 : cutEval 4 f2436_state_r7_1_2_3_2_3_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_3_2_3_0_3]
  rfl
def f2436_state_r7_1_2_3_2_3_0_4 : CutState := ⟨11,[6145,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_3_2_3_0_4 : frontier 4 3 f2436_state_r7_1_2_3_2_3_0_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_0_4 : cutEval 4 f2436_state_r7_1_2_3_2_3_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_3_2_3_0_4]
  rfl
def f2436_state_r7_1_2_3_2_3_0 : CutState := ⟨12,[6145,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_3_2_3_0 : frontier 4 1 f2436_state_r7_1_2_3_2_3_0 = [f2436_state_r7_1_2_3_2_3_0_0, f2436_state_r7_1_2_3_2_3_0_1, f2436_state_r7_1_2_3_2_3_0_2, f2436_state_r7_1_2_3_2_3_0_3, f2436_state_r7_1_2_3_2_3_0_4] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_0 : cutEval 4 f2436_state_r7_1_2_3_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_2_3_0]
  simp [f2436_done_r7_1_2_3_2_3_0_0, f2436_done_r7_1_2_3_2_3_0_1, f2436_done_r7_1_2_3_2_3_0_2, f2436_done_r7_1_2_3_2_3_0_3, f2436_done_r7_1_2_3_2_3_0_4]
def f2436_state_r7_1_2_3_2_3_1 : CutState := ⟨12,[6176,9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[]),(false,[196,324,2116,4164]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_3_2_3_1 : frontier 4 1 f2436_state_r7_1_2_3_2_3_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_1 : cutEval 4 f2436_state_r7_1_2_3_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_2_3_1]
  rfl
def f2436_state_r7_1_2_3_2_3_2 : CutState := ⟨12,[9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_2_3_2 : frontier 4 1 f2436_state_r7_1_2_3_2_3_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3_2 : cutEval 4 f2436_state_r7_1_2_3_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_2_3_2]
  rfl
def f2436_state_r7_1_2_3_2_3 : CutState := ⟨13,[9248,8708,2576,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_3_2_3 : frontier 4 1 f2436_state_r7_1_2_3_2_3 = [f2436_state_r7_1_2_3_2_3_0, f2436_state_r7_1_2_3_2_3_1, f2436_state_r7_1_2_3_2_3_2] := by decide +kernel
theorem f2436_done_r7_1_2_3_2_3 : cutEval 4 f2436_state_r7_1_2_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_3_2_3]
  simp [f2436_done_r7_1_2_3_2_3_0, f2436_done_r7_1_2_3_2_3_1, f2436_done_r7_1_2_3_2_3_2]
end ShanDenseSearch
