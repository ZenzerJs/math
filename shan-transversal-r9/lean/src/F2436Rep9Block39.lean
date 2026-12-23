import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block37
import F2436Rep9Block38
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_4_0_3_1_0 : CutState := ⟨11,[145,10244,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196]),(false,[2128]),(false,[224,352,1120,8288])],0,10⟩
theorem f2436_children_r9_0_2_4_0_3_1_0 : frontier 4 5 f2436_state_r9_0_2_4_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_1_0 : cutEval 4 f2436_state_r9_0_2_4_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_4_0_3_1_0]
  rfl
def f2436_state_r9_0_2_4_0_3_1_1 : CutState := ⟨11,[10244,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_3_1_1 : frontier 4 4 f2436_state_r9_0_2_4_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_1_1 : cutEval 4 f2436_state_r9_0_2_4_0_3_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_4_0_3_1_1]
  rfl
def f2436_state_r9_0_2_4_0_3_1 : CutState := ⟨12,[10244,9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[290,8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[532,4116]),(false,[164,292,1060]),(false,[196,4164]),(false,[2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r9_0_2_4_0_3_1 : frontier 4 1 f2436_state_r9_0_2_4_0_3_1 = [f2436_state_r9_0_2_4_0_3_1_0, f2436_state_r9_0_2_4_0_3_1_1] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_1 : cutEval 4 f2436_state_r9_0_2_4_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_3_1]
  simp [f2436_done_r9_0_2_4_0_3_1_0, f2436_done_r9_0_2_4_0_3_1_1]
def f2436_state_r9_0_2_4_0_3_2 : CutState := ⟨12,[9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_0_3_2 : frontier 4 1 f2436_state_r9_0_2_4_0_3_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3_2 : cutEval 4 f2436_state_r9_0_2_4_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_3_2]
  rfl
def f2436_state_r9_0_2_4_0_3 : CutState := ⟨13,[9232,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_4_0_3 : frontier 4 1 f2436_state_r9_0_2_4_0_3 = [f2436_state_r9_0_2_4_0_3_0, f2436_state_r9_0_2_4_0_3_1, f2436_state_r9_0_2_4_0_3_2] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_3 : cutEval 4 f2436_state_r9_0_2_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_3]
  simp [f2436_done_r9_0_2_4_0_3_0, f2436_done_r9_0_2_4_0_3_1, f2436_done_r9_0_2_4_0_3_2]
def f2436_state_r9_0_2_4_0_4 : CutState := ⟨13,[9248,4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r9_0_2_4_0_4 : frontier 4 5 f2436_state_r9_0_2_4_0_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_4 : cutEval 4 f2436_state_r9_0_2_4_0_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_4_0_4]
  rfl
def f2436_state_r9_0_2_4_0_5 : CutState := ⟨13,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_2_4_0_5 : frontier 4 1 f2436_state_r9_0_2_4_0_5 = [] := by decide +kernel
theorem f2436_done_r9_0_2_4_0_5 : cutEval 4 f2436_state_r9_0_2_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0_5]
  rfl
def f2436_state_r9_0_2_4_0 : CutState := ⟨14,[4609,2592,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_2_4_0 : frontier 4 1 f2436_state_r9_0_2_4_0 = [f2436_state_r9_0_2_4_0_0, f2436_state_r9_0_2_4_0_1, f2436_state_r9_0_2_4_0_2, f2436_state_r9_0_2_4_0_3, f2436_state_r9_0_2_4_0_4, f2436_state_r9_0_2_4_0_5] := by decide +kernel
theorem f2436_done_r9_0_2_4_0 : cutEval 4 f2436_state_r9_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_4_0]
  simp [f2436_done_r9_0_2_4_0_0, f2436_done_r9_0_2_4_0_1, f2436_done_r9_0_2_4_0_2, f2436_done_r9_0_2_4_0_3, f2436_done_r9_0_2_4_0_4, f2436_done_r9_0_2_4_0_5]
end ShanDenseSearch
