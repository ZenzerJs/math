import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block38
import F2436Rep8Block39
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_4_1_3 : CutState := ⟨13,[9232,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,4113]),(false,[161,1057,8225]),(false,[266,1034,2058,4106]),(false,[2066,4114]),(false,[]),(false,[2114,4162]),(false,[268,1036,4108,8204]),(false,[]),(false,[1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_1_3 : frontier 4 1 f2436_state_r8_0_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_3 : cutEval 4 f2436_state_r8_0_1_4_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_3]
  rfl
def f2436_state_r8_0_1_4_1_4 : CutState := ⟨13,[9248,8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[]),(false,[8260]),(false,[208,592,1104]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r8_0_1_4_1_4 : frontier 4 1 f2436_state_r8_0_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_4 : cutEval 4 f2436_state_r8_0_1_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_4]
  rfl
def f2436_state_r8_0_1_4_1_5 : CutState := ⟨13,[8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_0_1_4_1_5 : frontier 4 1 f2436_state_r8_0_1_4_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_1_5 : cutEval 4 f2436_state_r8_0_1_4_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1_5]
  rfl
def f2436_state_r8_0_1_4_1 : CutState := ⟨14,[8706,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r8_0_1_4_1 : frontier 4 1 f2436_state_r8_0_1_4_1 = [f2436_state_r8_0_1_4_1_0, f2436_state_r8_0_1_4_1_1, f2436_state_r8_0_1_4_1_2, f2436_state_r8_0_1_4_1_3, f2436_state_r8_0_1_4_1_4, f2436_state_r8_0_1_4_1_5] := by decide +kernel
theorem f2436_done_r8_0_1_4_1 : cutEval 4 f2436_state_r8_0_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_1]
  simp [f2436_done_r8_0_1_4_1_0, f2436_done_r8_0_1_4_1_1, f2436_done_r8_0_1_4_1_2, f2436_done_r8_0_1_4_1_3, f2436_done_r8_0_1_4_1_4, f2436_done_r8_0_1_4_1_5]
def f2436_state_r8_0_1_4_2_0 : CutState := ⟨13,[9217,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[]),(false,[140,268,1036,4108]),(false,[148,1044,4116]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_2_0 : frontier 4 6 f2436_state_r8_0_1_4_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_0 : cutEval 4 f2436_state_r8_0_1_4_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_1_4_2_0]
  rfl
def f2436_state_r8_0_1_4_2_1_0_0 : CutState := ⟨11,[145,10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266,2058,4106]),(false,[530,4114]),(false,[]),(false,[4162]),(false,[1036,4108]),(false,[1044]),(false,[292,8228]),(false,[8260]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r8_0_1_4_2_1_0_0 : frontier 4 1 f2436_state_r8_0_1_4_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0_0 : cutEval 4 f2436_state_r8_0_1_4_2_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_1_0_0]
  rfl
def f2436_state_r8_0_1_4_2_1_0_1 : CutState := ⟨11,[529,10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[292,8228]),(false,[324,8260]),(false,[1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_1_4_2_1_0_1 : frontier 4 4 f2436_state_r8_0_1_4_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0_1 : cutEval 4 f2436_state_r8_0_1_4_2_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_4_2_1_0_1]
  rfl
def f2436_state_r8_0_1_4_2_1_0_2 : CutState := ⟨11,[1041,10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,2058,4106]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[]),(false,[292,8228]),(false,[324,8260]),(false,[592]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_1_4_2_1_0_2 : frontier 4 3 f2436_state_r8_0_1_4_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0_2 : cutEval 4 f2436_state_r8_0_1_4_2_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_4_2_1_0_2]
  rfl
end ShanDenseSearch
