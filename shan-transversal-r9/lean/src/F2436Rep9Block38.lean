import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_4_0_1 : CutState := ⟨13,[9218,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[530,2066,4114]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,1060,8228]),(false,[]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_0_1 : frontier 4 6 f2436_state_r9_0_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_1 : cutEval 4 f2436_state_r9_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_0_2_4_0_1]
  rfl
def f2436_state_r9_0_2_4_0_2_0 : CutState := ⟨12,[10242,9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[162,290,1058]),(false,[]),(false,[140,524,2060,4108]),(false,[2068]),(false,[292]),(false,[2116]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_2_0 : frontier 4 4 f2436_state_r9_0_2_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_2_0 : cutEval 4 f2436_state_r9_0_2_4_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_0_2_0]
  rfl
def f2436_state_r9_0_2_4_0_2_1 : CutState := ⟨12,[10256,9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[290,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,4116]),(false,[292]),(false,[196,2116,4164]),(false,[]),(false,[352,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_2_1 : frontier 4 1 f2436_state_r9_0_2_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_2_1 : cutEval 4 f2436_state_r9_0_2_4_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_2_1]
  rfl
def f2436_state_r9_0_2_4_0_2_2 : CutState := ⟨12,[9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_0_2_2 : frontier 4 1 f2436_state_r9_0_2_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_2_2 : cutEval 4 f2436_state_r9_0_2_4_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_2_2]
  rfl
def f2436_state_r9_0_2_4_0_2 : CutState := ⟨13,[9220,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_0_2 : frontier 4 1 f2436_state_r9_0_2_4_0_2 = [f2436_state_r9_0_2_4_0_2_0, f2436_state_r9_0_2_4_0_2_1, f2436_state_r9_0_2_4_0_2_2] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_2 : cutEval 4 f2436_state_r9_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_2]
  simp [f2436_done_r9_0_2_4_0_2_0, f2436_done_r9_0_2_4_0_2_1, f2436_done_r9_0_2_4_0_2_2]
def f2436_state_r9_0_2_4_0_3_0_0 : CutState := ⟨11,[145,10242,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,290,1058]),(false,[194]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[2116]),(false,[2128]),(false,[224,352,1120,8288])],0,10⟩
theorem f2436_children_r9_0_2_4_0_3_0_0 : frontier 4 4 f2436_state_r9_0_2_4_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_0_0 : cutEval 4 f2436_state_r9_0_2_4_0_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_0_3_0_0]
  rfl
def f2436_state_r9_0_2_4_0_3_0_1 : CutState := ⟨11,[10242,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[2116]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_3_0_1 : frontier 4 4 f2436_state_r9_0_2_4_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_0_1 : cutEval 4 f2436_state_r9_0_2_4_0_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_0_3_0_1]
  rfl
def f2436_state_r9_0_2_4_0_3_0 : CutState := ⟨12,[10242,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[2068]),(false,[292,8228]),(false,[2116]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_3_0 : frontier 4 1 f2436_state_r9_0_2_4_0_3_0 = [f2436_state_r9_0_2_4_0_3_0_0, f2436_state_r9_0_2_4_0_3_0_1] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_0 : cutEval 4 f2436_state_r9_0_2_4_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_3_0]
  simp [f2436_done_r9_0_2_4_0_3_0_0, f2436_done_r9_0_2_4_0_3_0_1]
end ShanDenseSearch
