import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_4_2_1_0_3 : CutState := ⟨11,[4113,10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[592,1104]),(false,[8288])],0,10⟩
theorem f2436_children_r8_0_1_4_2_1_0_3 : frontier 4 4 f2436_state_r8_0_1_4_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0_3 : cutEval 4 f2436_state_r8_0_1_4_2_1_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_4_2_1_0_3]
  rfl
def f2436_state_r8_0_1_4_2_1_0_4 : CutState := ⟨11,[10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[292,8228]),(false,[324,8260]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r8_0_1_4_2_1_0_4 : frontier 4 4 f2436_state_r8_0_1_4_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0_4 : cutEval 4 f2436_state_r8_0_1_4_2_1_0_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_4_2_1_0_4]
  rfl
def f2436_state_r8_0_1_4_2_1_0 : CutState := ⟨12,[10256,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[292,8228]),(false,[324,8260]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r8_0_1_4_2_1_0 : frontier 4 1 f2436_state_r8_0_1_4_2_1_0 = [f2436_state_r8_0_1_4_2_1_0_0, f2436_state_r8_0_1_4_2_1_0_1, f2436_state_r8_0_1_4_2_1_0_2, f2436_state_r8_0_1_4_2_1_0_3, f2436_state_r8_0_1_4_2_1_0_4] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_0 : cutEval 4 f2436_state_r8_0_1_4_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_1_0]
  simp [f2436_done_r8_0_1_4_2_1_0_0, f2436_done_r8_0_1_4_2_1_0_1, f2436_done_r8_0_1_4_2_1_0_2, f2436_done_r8_0_1_4_2_1_0_3, f2436_done_r8_0_1_4_2_1_0_4]
def f2436_state_r8_0_1_4_2_1_1 : CutState := ⟨12,[10272,9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,2058,4106]),(false,[2066]),(false,[]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[]),(false,[164,292,1060]),(false,[324,8260]),(false,[]),(false,[1120])],0,11⟩
theorem f2436_children_r8_0_1_4_2_1_1 : frontier 4 1 f2436_state_r8_0_1_4_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_1 : cutEval 4 f2436_state_r8_0_1_4_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_1_1]
  rfl
def f2436_state_r8_0_1_4_2_1_2 : CutState := ⟨12,[9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_2_1_2 : frontier 4 1 f2436_state_r8_0_1_4_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1_2 : cutEval 4 f2436_state_r8_0_1_4_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_1_2]
  rfl
def f2436_state_r8_0_1_4_2_1 : CutState := ⟨13,[9218,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530,2066,4114]),(false,[2082]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[1044]),(false,[164,292,1060,8228]),(false,[324,8260]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_2_1 : frontier 4 1 f2436_state_r8_0_1_4_2_1 = [f2436_state_r8_0_1_4_2_1_0, f2436_state_r8_0_1_4_2_1_1, f2436_state_r8_0_1_4_2_1_2] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_1 : cutEval 4 f2436_state_r8_0_1_4_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_1]
  simp [f2436_done_r8_0_1_4_2_1_0, f2436_done_r8_0_1_4_2_1_1, f2436_done_r8_0_1_4_2_1_2]
def f2436_state_r8_0_1_4_2_2 : CutState := ⟨13,[9220,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[266,1034,2058,4106]),(false,[530]),(false,[]),(false,[]),(false,[140,268,4108]),(false,[148,4116]),(false,[164,292]),(false,[196,324,4164]),(false,[592,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_2_2 : frontier 4 1 f2436_state_r8_0_1_4_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_2 : cutEval 4 f2436_state_r8_0_1_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_4_2_2]
  rfl
def f2436_state_r8_0_1_4_2_3 : CutState := ⟨13,[9232,8712,4640,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,4113]),(false,[161,1057,8225]),(false,[266,1034,2058,4106]),(false,[530,2066,4114]),(false,[]),(false,[2114,4162]),(false,[268,1036,4108]),(false,[148,4116]),(false,[164,292,1060,8228]),(false,[324,4164,8260]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_4_2_3 : frontier 4 2 f2436_state_r8_0_1_4_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_4_2_3 : cutEval 4 f2436_state_r8_0_1_4_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_1_4_2_3]
  rfl
end ShanDenseSearch
