import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block54
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_3_2_4_0_0_1 : CutState := ⟨11,[273,10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[8272]),(false,[2144])],0,10⟩
theorem f2436_children_r6_1_3_2_4_0_0_1 : frontier 4 2 f2436_state_r6_1_3_2_4_0_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0_1 : cutEval 4 f2436_state_r6_1_3_2_4_0_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_1_3_2_4_0_0_1]
  rfl
def f2436_state_r6_1_3_2_4_0_0_2 : CutState := ⟨11,[1041,10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084]),(false,[196,324,2116]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r6_1_3_2_4_0_0_2 : frontier 4 4 f2436_state_r6_1_3_2_4_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0_2 : cutEval 4 f2436_state_r6_1_3_2_4_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_3_2_4_0_0_2]
  rfl
def f2436_state_r6_1_3_2_4_0_0_3 : CutState := ⟨11,[8209,10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[336]),(false,[2144])],0,10⟩
theorem f2436_children_r6_1_3_2_4_0_0_3 : frontier 4 4 f2436_state_r6_1_3_2_4_0_0_3 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0_3 : cutEval 4 f2436_state_r6_1_3_2_4_0_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_3_2_4_0_0_3]
  rfl
def f2436_state_r6_1_3_2_4_0_0_4 : CutState := ⟨11,[10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r6_1_3_2_4_0_0_4 : frontier 4 3 f2436_state_r6_1_3_2_4_0_0_4 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0_4 : cutEval 4 f2436_state_r6_1_3_2_4_0_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r6_1_3_2_4_0_0_4]
  rfl
def f2436_state_r6_1_3_2_4_0_0 : CutState := ⟨12,[10248,6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r6_1_3_2_4_0_0 : frontier 4 1 f2436_state_r6_1_3_2_4_0_0 = [f2436_state_r6_1_3_2_4_0_0_0, f2436_state_r6_1_3_2_4_0_0_1, f2436_state_r6_1_3_2_4_0_0_2, f2436_state_r6_1_3_2_4_0_0_3, f2436_state_r6_1_3_2_4_0_0_4] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_0 : cutEval 4 f2436_state_r6_1_3_2_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_0_0]
  simp [f2436_done_r6_1_3_2_4_0_0_0, f2436_done_r6_1_3_2_4_0_0_1, f2436_done_r6_1_3_2_4_0_0_2, f2436_done_r6_1_3_2_4_0_0_3, f2436_done_r6_1_3_2_4_0_0_4]
def f2436_state_r6_1_3_2_4_0_1 : CutState := ⟨12,[6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_3_2_4_0_1 : frontier 4 1 f2436_state_r6_1_3_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0_1 : cutEval 4 f2436_state_r6_1_3_2_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_0_1]
  rfl
def f2436_state_r6_1_3_2_4_0 : CutState := ⟨13,[6145,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,273,1041,8209]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_3_2_4_0 : frontier 4 1 f2436_state_r6_1_3_2_4_0 = [f2436_state_r6_1_3_2_4_0_0, f2436_state_r6_1_3_2_4_0_1] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_0 : cutEval 4 f2436_state_r6_1_3_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_0]
  simp [f2436_done_r6_1_3_2_4_0_0, f2436_done_r6_1_3_2_4_0_1]
def f2436_state_r6_1_3_2_4_1 : CutState := ⟨13,[6176,9248,8708,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,4113,8209]),(false,[161,289,545]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[]),(false,[196,324,2116,4164]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r6_1_3_2_4_1 : frontier 4 1 f2436_state_r6_1_3_2_4_1 = [] := by decide +kernel
theorem f2436_done_r6_1_3_2_4_1 : cutEval 4 f2436_state_r6_1_3_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_3_2_4_1]
  rfl
end ShanDenseSearch
