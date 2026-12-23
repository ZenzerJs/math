import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block70
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_2_2_1_1 : CutState := ⟨12,[10272,9220,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,2060]),(false,[276]),(false,[]),(false,[196,324,2116]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r8_0_3_2_2_1_1 : frontier 4 1 f2436_state_r8_0_3_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_1_1 : cutEval 4 f2436_state_r8_0_3_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_2_2_1_1]
  rfl
def f2436_state_r8_0_3_2_2_1_2 : CutState := ⟨12,[9220,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[546]),(false,[]),(false,[140,268,2060]),(false,[148,276]),(false,[2084]),(false,[196,324,2116]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_2_2_1_2 : frontier 4 1 f2436_state_r8_0_3_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_1_2 : cutEval 4 f2436_state_r8_0_3_2_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_2_2_1_2]
  rfl
def f2436_state_r8_0_3_2_2_1 : CutState := ⟨13,[9220,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042]),(false,[546]),(false,[]),(false,[140,268,2060]),(false,[148,276]),(false,[2084]),(false,[196,324,2116]),(false,[1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_2_2_1 : frontier 4 1 f2436_state_r8_0_3_2_2_1 = [f2436_state_r8_0_3_2_2_1_0, f2436_state_r8_0_3_2_2_1_1, f2436_state_r8_0_3_2_2_1_2] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_1 : cutEval 4 f2436_state_r8_0_3_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_2_2_1]
  simp [f2436_done_r8_0_3_2_2_1_0, f2436_done_r8_0_3_2_2_1_1, f2436_done_r8_0_3_2_2_1_2]
def f2436_state_r8_0_3_2_2_2 : CutState := ⟨13,[9232,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[266,1034,2058,4106]),(false,[146,4114]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,2060]),(false,[148,276]),(false,[]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_2_2_2 : frontier 4 1 f2436_state_r8_0_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_2 : cutEval 4 f2436_state_r8_0_3_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_2_2_2]
  rfl
def f2436_state_r8_0_3_2_2_3_0_0 : CutState := ⟨11,[145,10242,9248,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[1034,4106]),(false,[1042]),(false,[546,4130]),(false,[4162]),(false,[140,268,1036,2060]),(false,[276,8212]),(false,[]),(false,[324,8260]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r8_0_3_2_2_3_0_0 : frontier 4 1 f2436_state_r8_0_3_2_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_3_0_0 : cutEval 4 f2436_state_r8_0_3_2_2_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_2_2_3_0_0]
  rfl
def f2436_state_r8_0_3_2_2_3_0_1 : CutState := ⟨11,[1041,10242,9248,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[266,1034,4106]),(false,[]),(false,[546,4130]),(false,[4162]),(false,[140,268,1036,2060]),(false,[276,8212]),(false,[2084]),(false,[324,2116,8260]),(false,[8272]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_2_2_3_0_1 : frontier 4 3 f2436_state_r8_0_3_2_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_3_0_1 : cutEval 4 f2436_state_r8_0_3_2_2_3_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_2_2_3_0_1]
  rfl
def f2436_state_r8_0_3_2_2_3_0_2 : CutState := ⟨11,[4113,10242,9248,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[266,1034,4106]),(false,[1042]),(false,[546,4130]),(false,[4162]),(false,[140,268]),(false,[276,8212]),(false,[2084]),(false,[8260]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_2_2_3_0_2 : frontier 4 3 f2436_state_r8_0_3_2_2_3_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_3_0_2 : cutEval 4 f2436_state_r8_0_3_2_2_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_2_2_3_0_2]
  rfl
def f2436_state_r8_0_3_2_2_3_0_3 : CutState := ⟨11,[8209,10242,9248,8712,4612,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[1034,4106]),(false,[1042]),(false,[546,4130]),(false,[4162]),(false,[140,268,1036,2060]),(false,[276]),(false,[2084]),(false,[324,2116,8260]),(false,[1104]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_2_2_3_0_3 : frontier 4 3 f2436_state_r8_0_3_2_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_2_2_3_0_3 : cutEval 4 f2436_state_r8_0_3_2_2_3_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_2_2_3_0_3]
  rfl
end ShanDenseSearch
