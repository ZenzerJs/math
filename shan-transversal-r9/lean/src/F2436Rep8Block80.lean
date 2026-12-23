import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block79
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_0_0_2_0 : CutState := ⟨12,[10244,9224,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,268,524,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r8_0_4_0_0_2_0 : frontier 4 4 f2436_state_r8_0_4_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_2_0 : cutEval 4 f2436_state_r8_0_4_0_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_4_0_0_2_0]
  rfl
def f2436_state_r8_0_4_0_0_2_1 : CutState := ⟨12,[10256,9224,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[4114]),(false,[290]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[8228]),(false,[]),(false,[592]),(false,[352,8288])],0,11⟩
theorem f2436_children_r8_0_4_0_0_2_1 : frontier 4 5 f2436_state_r8_0_4_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_2_1 : cutEval 4 f2436_state_r8_0_4_0_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_0_0_2_1]
  rfl
def f2436_state_r8_0_4_0_0_2_2 : CutState := ⟨12,[9224,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_0_2_2 : frontier 4 1 f2436_state_r8_0_4_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_2_2 : cutEval 4 f2436_state_r8_0_4_0_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_0_2_2]
  rfl
def f2436_state_r8_0_4_0_0_2 : CutState := ⟨13,[9224,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_0_2 : frontier 4 1 f2436_state_r8_0_4_0_0_2 = [f2436_state_r8_0_4_0_0_2_0, f2436_state_r8_0_4_0_0_2_1, f2436_state_r8_0_4_0_0_2_2] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_2 : cutEval 4 f2436_state_r8_0_4_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_0_2]
  simp [f2436_done_r8_0_4_0_0_2_0, f2436_done_r8_0_4_0_0_2_1, f2436_done_r8_0_4_0_0_2_2]
def f2436_state_r8_0_4_0_0_3 : CutState := ⟨13,[9232,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_0_3 : frontier 4 6 f2436_state_r8_0_4_0_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_3 : cutEval 4 f2436_state_r8_0_4_0_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_4_0_0_3]
  rfl
def f2436_state_r8_0_4_0_0_4 : CutState := ⟨13,[9248,8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[592]),(false,[224,352,4192])],1,11⟩
theorem f2436_children_r8_0_4_0_0_4 : frontier 4 1 f2436_state_r8_0_4_0_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_4 : cutEval 4 f2436_state_r8_0_4_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_0_4]
  rfl
def f2436_state_r8_0_4_0_0_5 : CutState := ⟨13,[8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_0_4_0_0_5 : frontier 4 1 f2436_state_r8_0_4_0_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_0_5 : cutEval 4 f2436_state_r8_0_4_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_0_5]
  rfl
def f2436_state_r8_0_4_0_0 : CutState := ⟨14,[8706,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],2,11⟩
theorem f2436_children_r8_0_4_0_0 : frontier 4 1 f2436_state_r8_0_4_0_0 = [f2436_state_r8_0_4_0_0_0, f2436_state_r8_0_4_0_0_1, f2436_state_r8_0_4_0_0_2, f2436_state_r8_0_4_0_0_3, f2436_state_r8_0_4_0_0_4, f2436_state_r8_0_4_0_0_5] := by decide +kernel
theorem f2436_done_r8_0_4_0_0 : cutEval 4 f2436_state_r8_0_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_0]
  simp [f2436_done_r8_0_4_0_0_0, f2436_done_r8_0_4_0_0_1, f2436_done_r8_0_4_0_0_2, f2436_done_r8_0_4_0_0_3, f2436_done_r8_0_4_0_0_4, f2436_done_r8_0_4_0_0_5]
end ShanDenseSearch
