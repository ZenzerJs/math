import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_3_0_3_2_0_0 : CutState := ⟨11,[145,10242,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266,522]),(false,[530,1042,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268]),(false,[2068]),(false,[292,2084,8228]),(false,[2116]),(false,[]),(false,[352])],0,10⟩
theorem f2436_children_r2_0_3_0_3_2_0_0 : frontier 4 3 f2436_state_r2_0_3_0_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_0_0 : cutEval 4 f2436_state_r2_0_3_0_3_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_3_0_3_2_0_0]
  rfl
def f2436_state_r2_0_3_0_3_2_0_1 : CutState := ⟨11,[1041,10242,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,266,522]),(false,[146,530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524]),(false,[2068]),(false,[292,2084]),(false,[2116]),(false,[208]),(false,[352])],0,10⟩
theorem f2436_children_r2_0_3_0_3_2_0_1 : frontier 4 4 f2436_state_r2_0_3_0_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_0_1 : cutEval 4 f2436_state_r2_0_3_0_3_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_3_0_3_2_0_1]
  rfl
def f2436_state_r2_0_3_0_3_2_0_2 : CutState := ⟨11,[10242,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522]),(false,[146,530,1042,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524]),(false,[2068]),(false,[292,2084,8228]),(false,[2116]),(false,[208]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_3_0_3_2_0_2 : frontier 4 4 f2436_state_r2_0_3_0_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_0_2 : cutEval 4 f2436_state_r2_0_3_0_3_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_3_0_3_2_0_2]
  rfl
def f2436_state_r2_0_3_0_3_2_0 : CutState := ⟨12,[10242,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522]),(false,[146,530,1042,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524]),(false,[2068]),(false,[292,2084,8228]),(false,[2116]),(false,[208]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_3_0_3_2_0 : frontier 4 1 f2436_state_r2_0_3_0_3_2_0 = [f2436_state_r2_0_3_0_3_2_0_0, f2436_state_r2_0_3_0_3_2_0_1, f2436_state_r2_0_3_0_3_2_0_2] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_0 : cutEval 4 f2436_state_r2_0_3_0_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_3_0_3_2_0]
  simp [f2436_done_r2_0_3_0_3_2_0_0, f2436_done_r2_0_3_0_3_2_0_1, f2436_done_r2_0_3_0_3_2_0_2]
def f2436_state_r2_0_3_0_3_2_1_0 : CutState := ⟨11,[145,10244,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266]),(false,[2066]),(false,[290,2082,8226]),(false,[2114]),(false,[140,268,524]),(false,[532,1044,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[]),(false,[352])],0,10⟩
theorem f2436_children_r2_0_3_0_3_2_1_0 : frontier 4 3 f2436_state_r2_0_3_0_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_1_0 : cutEval 4 f2436_state_r2_0_3_0_3_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_3_0_3_2_1_0]
  rfl
def f2436_state_r2_0_3_0_3_2_1_1 : CutState := ⟨11,[1041,10244,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,266,522]),(false,[2066]),(false,[290,2082]),(false,[2114]),(false,[140,268,524]),(false,[148,532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[208]),(false,[352])],0,10⟩
theorem f2436_children_r2_0_3_0_3_2_1_1 : frontier 4 4 f2436_state_r2_0_3_0_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_1_1 : cutEval 4 f2436_state_r2_0_3_0_3_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_3_0_3_2_1_1]
  rfl
def f2436_state_r2_0_3_0_3_2_1_2 : CutState := ⟨11,[10244,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522]),(false,[2066]),(false,[290,2082,8226]),(false,[2114]),(false,[140,268,524]),(false,[148,532,1044,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[208]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_3_0_3_2_1_2 : frontier 4 3 f2436_state_r2_0_3_0_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_1_2 : cutEval 4 f2436_state_r2_0_3_0_3_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_3_0_3_2_1_2]
  rfl
def f2436_state_r2_0_3_0_3_2_1 : CutState := ⟨12,[10244,6152,9224,4609,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522]),(false,[2066]),(false,[290,2082,8226]),(false,[2114]),(false,[140,268,524]),(false,[148,532,1044,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[208]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_3_0_3_2_1 : frontier 4 1 f2436_state_r2_0_3_0_3_2_1 = [f2436_state_r2_0_3_0_3_2_1_0, f2436_state_r2_0_3_0_3_2_1_1, f2436_state_r2_0_3_0_3_2_1_2] := by decide +kernel
theorem f2436_done_r2_0_3_0_3_2_1 : cutEval 4 f2436_state_r2_0_3_0_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_3_0_3_2_1]
  simp [f2436_done_r2_0_3_0_3_2_1_0, f2436_done_r2_0_3_0_3_2_1_1, f2436_done_r2_0_3_0_3_2_1_2]
end ShanDenseSearch
