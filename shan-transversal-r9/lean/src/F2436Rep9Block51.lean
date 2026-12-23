import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block45
import F2436Rep9Block46
import F2436Rep9Block48
import F2436Rep9Block49
import F2436Rep9Block50
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_3_4_0_5 : CutState := ⟨13,[4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_3_4_0_5 : frontier 4 1 f2436_state_r9_0_3_4_0_5 = [] := by decide +kernel
theorem f2436_done_r9_0_3_4_0_5 : cutEval 4 f2436_state_r9_0_3_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3_4_0_5]
  rfl
def f2436_state_r9_0_3_4_0 : CutState := ⟨14,[4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r9_0_3_4_0 : frontier 4 1 f2436_state_r9_0_3_4_0 = [f2436_state_r9_0_3_4_0_0, f2436_state_r9_0_3_4_0_1, f2436_state_r9_0_3_4_0_2, f2436_state_r9_0_3_4_0_3, f2436_state_r9_0_3_4_0_4, f2436_state_r9_0_3_4_0_5] := by decide +kernel
theorem f2436_done_r9_0_3_4_0 : cutEval 4 f2436_state_r9_0_3_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3_4_0]
  simp [f2436_done_r9_0_3_4_0_0, f2436_done_r9_0_3_4_0_1, f2436_done_r9_0_3_4_0_2, f2436_done_r9_0_3_4_0_3, f2436_done_r9_0_3_4_0_4, f2436_done_r9_0_3_4_0_5]
def f2436_state_r9_0_3_4_1 : CutState := ⟨14,[4624,2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,1041]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[224,1120])],2,11⟩
theorem f2436_children_r9_0_3_4_1 : frontier 4 5 f2436_state_r9_0_3_4_1 = [] := by decide +kernel
theorem f2436_done_r9_0_3_4_1 : cutEval 4 f2436_state_r9_0_3_4_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_3_4_1]
  rfl
def f2436_state_r9_0_3_4_2 : CutState := ⟨14,[2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_0_3_4_2 : frontier 4 1 f2436_state_r9_0_3_4_2 = [] := by decide +kernel
theorem f2436_done_r9_0_3_4_2 : cutEval 4 f2436_state_r9_0_3_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3_4_2]
  rfl
def f2436_state_r9_0_3_4 : CutState := ⟨15,[2592,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248]),(false,[145,529,1041,4113]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],3,11⟩
theorem f2436_children_r9_0_3_4 : frontier 4 1 f2436_state_r9_0_3_4 = [f2436_state_r9_0_3_4_0, f2436_state_r9_0_3_4_1, f2436_state_r9_0_3_4_2] := by decide +kernel
theorem f2436_done_r9_0_3_4 : cutEval 4 f2436_state_r9_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3_4]
  simp [f2436_done_r9_0_3_4_0, f2436_done_r9_0_3_4_1, f2436_done_r9_0_3_4_2]
def f2436_state_r9_0_3_5 : CutState := ⟨15,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r9_0_3_5 : frontier 4 1 f2436_state_r9_0_3_5 = [] := by decide +kernel
theorem f2436_done_r9_0_3_5 : cutEval 4 f2436_state_r9_0_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3_5]
  rfl
def f2436_state_r9_0_3 : CutState := ⟨16,[8464,2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4624]),(true,[9217,9218,9220,9224,9248]),(true,[10242,10244,10248,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],4,11⟩
theorem f2436_children_r9_0_3 : frontier 4 1 f2436_state_r9_0_3 = [f2436_state_r9_0_3_0, f2436_state_r9_0_3_1, f2436_state_r9_0_3_2, f2436_state_r9_0_3_3, f2436_state_r9_0_3_4, f2436_state_r9_0_3_5] := by decide +kernel
theorem f2436_done_r9_0_3 : cutEval 4 f2436_state_r9_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_3]
  simp [f2436_done_r9_0_3_0, f2436_done_r9_0_3_1, f2436_done_r9_0_3_2, f2436_done_r9_0_3_3, f2436_done_r9_0_3_4, f2436_done_r9_0_3_5]
def f2436_state_r9_0_4_0_0_0 : CutState := ⟨13,[9217,4609,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r9_0_4_0_0_0 : frontier 4 3 f2436_state_r9_0_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_4_0_0_0 : cutEval 4 f2436_state_r9_0_4_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_4_0_0_0]
  rfl
end ShanDenseSearch
