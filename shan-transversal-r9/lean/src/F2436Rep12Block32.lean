import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_3_4_0_2_0_2 : CutState := ⟨11,[10242,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522,1034]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524,1036,8204]),(false,[2068]),(false,[292,8228]),(false,[2116]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_3_4_0_2_0_2 : frontier 4 4 f2436_state_r12_0_3_4_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_0_2 : cutEval 4 f2436_state_r12_0_3_4_0_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_2_0_2]
  rfl
def f2436_state_r12_0_3_4_0_2_0 : CutState := ⟨12,[10242,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524,1036,8204]),(false,[2068]),(false,[292,8228]),(false,[2116]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_3_4_0_2_0 : frontier 4 1 f2436_state_r12_0_3_4_0_2_0 = [f2436_state_r12_0_3_4_0_2_0_0, f2436_state_r12_0_3_4_0_2_0_1, f2436_state_r12_0_3_4_0_2_0_2] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_0 : cutEval 4 f2436_state_r12_0_3_4_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_2_0]
  simp [f2436_done_r12_0_3_4_0_2_0_0, f2436_done_r12_0_3_4_0_2_0_1, f2436_done_r12_0_3_4_0_2_0_2]
def f2436_state_r12_0_3_4_0_2_1_0 : CutState := ⟨11,[145,10244,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,266,1034]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,268,524,1036]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,2128,4176]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_3_4_0_2_1_0 : frontier 4 4 f2436_state_r12_0_3_4_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_1_0 : cutEval 4 f2436_state_r12_0_3_4_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_2_1_0]
  rfl
def f2436_state_r12_0_3_4_0_2_1_1 : CutState := ⟨11,[1041,10244,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034,8202]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,524,1036]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,2128,4176]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_3_4_0_2_1_1 : frontier 4 4 f2436_state_r12_0_3_4_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_1_1 : cutEval 4 f2436_state_r12_0_3_4_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_2_1_1]
  rfl
def f2436_state_r12_0_3_4_0_2_1_2 : CutState := ⟨11,[10244,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,268,524,1036]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_3_4_0_2_1_2 : frontier 4 4 f2436_state_r12_0_3_4_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_1_2 : cutEval 4 f2436_state_r12_0_3_4_0_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_3_4_0_2_1_2]
  rfl
def f2436_state_r12_0_3_4_0_2_1 : CutState := ⟨12,[10244,6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,268,524,1036]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[592,2128,4176]),(false,[352])],0,11⟩
theorem f2436_children_r12_0_3_4_0_2_1 : frontier 4 1 f2436_state_r12_0_3_4_0_2_1 = [f2436_state_r12_0_3_4_0_2_1_0, f2436_state_r12_0_3_4_0_2_1_1, f2436_state_r12_0_3_4_0_2_1_2] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_1 : cutEval 4 f2436_state_r12_0_3_4_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_2_1]
  simp [f2436_done_r12_0_3_4_0_2_1_0, f2436_done_r12_0_3_4_0_2_1_1, f2436_done_r12_0_3_4_0_2_1_2]
def f2436_state_r12_0_3_4_0_2_2 : CutState := ⟨12,[6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[352])],1,11⟩
theorem f2436_children_r12_0_3_4_0_2_2 : frontier 4 1 f2436_state_r12_0_3_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2_2 : cutEval 4 f2436_state_r12_0_3_4_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_2_2]
  rfl
def f2436_state_r12_0_3_4_0_2 : CutState := ⟨13,[6152,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[352])],1,11⟩
theorem f2436_children_r12_0_3_4_0_2 : frontier 4 1 f2436_state_r12_0_3_4_0_2 = [f2436_state_r12_0_3_4_0_2_0, f2436_state_r12_0_3_4_0_2_1, f2436_state_r12_0_3_4_0_2_2] := by decide +kernel
theorem f2436_done_r12_0_3_4_0_2 : cutEval 4 f2436_state_r12_0_3_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_3_4_0_2]
  simp [f2436_done_r12_0_3_4_0_2_0, f2436_done_r12_0_3_4_0_2_1, f2436_done_r12_0_3_4_0_2_2]
end ShanDenseSearch
