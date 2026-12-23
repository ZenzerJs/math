import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block80
import F2436Rep8Block82
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_4_0_2_3 : CutState := ⟨13,[9232,8712,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r8_0_4_0_2_3 : frontier 4 1 f2436_state_r8_0_4_0_2_3 = [f2436_state_r8_0_4_0_2_3_0, f2436_state_r8_0_4_0_2_3_1, f2436_state_r8_0_4_0_2_3_2] := by decide +kernel
theorem f2436_done_r8_0_4_0_2_3 : cutEval 4 f2436_state_r8_0_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_2_3]
  simp [f2436_done_r8_0_4_0_2_3_0, f2436_done_r8_0_4_0_2_3_1, f2436_done_r8_0_4_0_2_3_2]
def f2436_state_r8_0_4_0_2_4 : CutState := ⟨13,[9248,8712,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[530]),(false,[162,290,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[532]),(false,[164,292,4132]),(false,[196,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r8_0_4_0_2_4 : frontier 4 2 f2436_state_r8_0_4_0_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_2_4 : cutEval 4 f2436_state_r8_0_4_0_2_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_4_0_2_4]
  rfl
def f2436_state_r8_0_4_0_2_5 : CutState := ⟨13,[8712,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_0_2_5 : frontier 4 1 f2436_state_r8_0_4_0_2_5 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_2_5 : cutEval 4 f2436_state_r8_0_4_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_2_5]
  rfl
def f2436_state_r8_0_4_0_2 : CutState := ⟨14,[8712,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,268,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[592]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_0_2 : frontier 4 1 f2436_state_r8_0_4_0_2 = [f2436_state_r8_0_4_0_2_0, f2436_state_r8_0_4_0_2_1, f2436_state_r8_0_4_0_2_2, f2436_state_r8_0_4_0_2_3, f2436_state_r8_0_4_0_2_4, f2436_state_r8_0_4_0_2_5] := by decide +kernel
theorem f2436_done_r8_0_4_0_2 : cutEval 4 f2436_state_r8_0_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_2]
  simp [f2436_done_r8_0_4_0_2_0, f2436_done_r8_0_4_0_2_1, f2436_done_r8_0_4_0_2_2, f2436_done_r8_0_4_0_2_3, f2436_done_r8_0_4_0_2_4, f2436_done_r8_0_4_0_2_5]
def f2436_state_r8_0_4_0_3 : CutState := ⟨14,[8720,4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066,4114]),(false,[1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[1060,8228]),(false,[196,2116,4164]),(false,[2128,4176]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r8_0_4_0_3 : frontier 4 5 f2436_state_r8_0_4_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_3 : cutEval 4 f2436_state_r8_0_4_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_4_0_3]
  rfl
def f2436_state_r8_0_4_0_4 : CutState := ⟨14,[4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_0_4_0_4 : frontier 4 1 f2436_state_r8_0_4_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_4_0_4 : cutEval 4 f2436_state_r8_0_4_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0_4]
  rfl
def f2436_state_r8_0_4_0 : CutState := ⟨15,[4609,2592,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],3,11⟩
theorem f2436_children_r8_0_4_0 : frontier 4 1 f2436_state_r8_0_4_0 = [f2436_state_r8_0_4_0_0, f2436_state_r8_0_4_0_1, f2436_state_r8_0_4_0_2, f2436_state_r8_0_4_0_3, f2436_state_r8_0_4_0_4] := by decide +kernel
theorem f2436_done_r8_0_4_0 : cutEval 4 f2436_state_r8_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_0]
  simp [f2436_done_r8_0_4_0_0, f2436_done_r8_0_4_0_1, f2436_done_r8_0_4_0_2, f2436_done_r8_0_4_0_3, f2436_done_r8_0_4_0_4]
def f2436_state_r8_0_4_1_0_0 : CutState := ⟨13,[9218,8705,4610,2592,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[2066]),(false,[162,290]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[164,1060]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],1,11⟩
theorem f2436_children_r8_0_4_1_0_0 : frontier 4 1 f2436_state_r8_0_4_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_4_1_0_0 : cutEval 4 f2436_state_r8_0_4_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_4_1_0_0]
  rfl
end ShanDenseSearch
