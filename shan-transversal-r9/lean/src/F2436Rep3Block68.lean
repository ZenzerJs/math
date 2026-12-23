import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_2_3_0_0 : CutState := ⟨12,[10244,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[]),(false,[]),(false,[140,268,524,1036,4108]),(false,[]),(false,[4132]),(false,[196,324]),(false,[1104,8272]),(false,[224,1120,2144,4192])],0,11⟩
theorem f2436_children_r3_1_0_2_3_0_0 : frontier 4 1 f2436_state_r3_1_0_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_0 : cutEval 4 f2436_state_r3_1_0_2_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_3_0_0]
  rfl
def f2436_state_r3_1_0_2_3_0_1_0 : CutState := ⟨11,[145,10248,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524]),(false,[8212]),(false,[2084,4132]),(false,[196,324]),(false,[8272]),(false,[2144])],0,10⟩
theorem f2436_children_r3_1_0_2_3_0_1_0 : frontier 4 4 f2436_state_r3_1_0_2_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_1_0 : cutEval 4 f2436_state_r3_1_0_2_3_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_2_3_0_1_0]
  rfl
def f2436_state_r3_1_0_2_3_0_1_1 : CutState := ⟨11,[1041,10248,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,1034,4106]),(false,[8210]),(false,[162,1058]),(false,[194]),(false,[268,1036]),(false,[8212]),(false,[2084]),(false,[324,2116]),(false,[8272]),(false,[2144])],0,10⟩
theorem f2436_children_r3_1_0_2_3_0_1_1 : frontier 4 3 f2436_state_r3_1_0_2_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_1_1 : cutEval 4 f2436_state_r3_1_0_2_3_0_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_0_2_3_0_1_1]
  rfl
def f2436_state_r3_1_0_2_3_0_1_2 : CutState := ⟨11,[10248,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_0_2_3_0_1_2 : frontier 4 4 f2436_state_r3_1_0_2_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_1_2 : cutEval 4 f2436_state_r3_1_0_2_3_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_0_2_3_0_1_2]
  rfl
def f2436_state_r3_1_0_2_3_0_1 : CutState := ⟨12,[10248,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_0_2_3_0_1 : frontier 4 1 f2436_state_r3_1_0_2_3_0_1 = [f2436_state_r3_1_0_2_3_0_1_0, f2436_state_r3_1_0_2_3_0_1_1, f2436_state_r3_1_0_2_3_0_1_2] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_1 : cutEval 4 f2436_state_r3_1_0_2_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_3_0_1]
  simp [f2436_done_r3_1_0_2_3_0_1_0, f2436_done_r3_1_0_2_3_0_1_1, f2436_done_r3_1_0_2_3_0_1_2]
def f2436_state_r3_1_0_2_3_0_2 : CutState := ⟨12,[10256,6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[1042]),(false,[]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116]),(false,[1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_0_2_3_0_2 : frontier 4 1 f2436_state_r3_1_0_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_2 : cutEval 4 f2436_state_r3_1_0_2_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_3_0_2]
  rfl
def f2436_state_r3_1_0_2_3_0_3 : CutState := ⟨12,[6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[1104,8272]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_1_0_2_3_0_3 : frontier 4 1 f2436_state_r3_1_0_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0_3 : cutEval 4 f2436_state_r3_1_0_2_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_3_0_3]
  rfl
def f2436_state_r3_1_0_2_3_0 : CutState := ⟨13,[6145,8736,4624,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[2084,4132]),(false,[196,324,2116]),(false,[1104,8272]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_1_0_2_3_0 : frontier 4 1 f2436_state_r3_1_0_2_3_0 = [f2436_state_r3_1_0_2_3_0_0, f2436_state_r3_1_0_2_3_0_1, f2436_state_r3_1_0_2_3_0_2, f2436_state_r3_1_0_2_3_0_3] := by decide +kernel
theorem f2436_done_r3_1_0_2_3_0 : cutEval 4 f2436_state_r3_1_0_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_2_3_0]
  simp [f2436_done_r3_1_0_2_3_0_0, f2436_done_r3_1_0_2_3_0_1, f2436_done_r3_1_0_2_3_0_2, f2436_done_r3_1_0_2_3_0_3]
end ShanDenseSearch
