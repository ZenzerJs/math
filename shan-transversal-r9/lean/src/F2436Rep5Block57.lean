import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_1_0_3_1_3_0_0 : CutState := ⟨11,[145,10248,9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[545,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r5_1_0_3_1_3_0_0 : frontier 4 1 f2436_state_r5_1_0_3_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_0_0 : cutEval 4 f2436_state_r5_1_0_3_1_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1_3_0_0]
  rfl
def f2436_state_r5_1_0_3_1_3_0_1 : CutState := ⟨11,[1041,10248,9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081,4129]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084]),(false,[196,324,2116]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r5_1_0_3_1_3_0_1 : frontier 4 4 f2436_state_r5_1_0_3_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_0_1 : cutEval 4 f2436_state_r5_1_0_3_1_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r5_1_0_3_1_3_0_1]
  rfl
def f2436_state_r5_1_0_3_1_3_0_2 : CutState := ⟨11,[4113,10248,9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[324]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r5_1_0_3_1_3_0_2 : frontier 4 3 f2436_state_r5_1_0_3_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_0_2 : cutEval 4 f2436_state_r5_1_0_3_1_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_0_3_1_3_0_2]
  rfl
def f2436_state_r5_1_0_3_1_3_0_3 : CutState := ⟨11,[10248,9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r5_1_0_3_1_3_0_3 : frontier 4 3 f2436_state_r5_1_0_3_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_0_3 : cutEval 4 f2436_state_r5_1_0_3_1_3_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_1_0_3_1_3_0_3]
  rfl
def f2436_state_r5_1_0_3_1_3_0 : CutState := ⟨12,[10248,9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,2081,4129]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r5_1_0_3_1_3_0 : frontier 4 1 f2436_state_r5_1_0_3_1_3_0 = [f2436_state_r5_1_0_3_1_3_0_0, f2436_state_r5_1_0_3_1_3_0_1, f2436_state_r5_1_0_3_1_3_0_2, f2436_state_r5_1_0_3_1_3_0_3] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_0 : cutEval 4 f2436_state_r5_1_0_3_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1_3_0]
  simp [f2436_done_r5_1_0_3_1_3_0_0, f2436_done_r5_1_0_3_1_3_0_1, f2436_done_r5_1_0_3_1_3_0_2, f2436_done_r5_1_0_3_1_3_0_3]
def f2436_state_r5_1_0_3_1_3_1 : CutState := ⟨12,[9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_1_0_3_1_3_1 : frontier 4 1 f2436_state_r5_1_0_3_1_3_1 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3_1 : cutEval 4 f2436_state_r5_1_0_3_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1_3_1]
  rfl
def f2436_state_r5_1_0_3_1_3 : CutState := ⟨13,[9248,8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248]),(false,[145,1041,4113]),(false,[161,545,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r5_1_0_3_1_3 : frontier 4 1 f2436_state_r5_1_0_3_1_3 = [f2436_state_r5_1_0_3_1_3_0, f2436_state_r5_1_0_3_1_3_1] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_3 : cutEval 4 f2436_state_r5_1_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1_3]
  simp [f2436_done_r5_1_0_3_1_3_0, f2436_done_r5_1_0_3_1_3_1]
def f2436_state_r5_1_0_3_1_4 : CutState := ⟨13,[8708,2576,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r5_1_0_3_1_4 : frontier 4 1 f2436_state_r5_1_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r5_1_0_3_1_4 : cutEval 4 f2436_state_r5_1_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_1_0_3_1_4]
  rfl
end ShanDenseSearch
