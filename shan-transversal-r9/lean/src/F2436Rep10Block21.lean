import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_3_2_0 : CutState := ⟨14,[4609,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r10_0_3_2_0 : frontier 4 1 f2436_state_r10_0_3_2_0 = [f2436_state_r10_0_3_2_0_0, f2436_state_r10_0_3_2_0_1, f2436_state_r10_0_3_2_0_2, f2436_state_r10_0_3_2_0_3] := by decide +kernel
theorem f2436_done_r10_0_3_2_0 : cutEval 4 f2436_state_r10_0_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_3_2_0]
  simp [f2436_done_r10_0_3_2_0_0, f2436_done_r10_0_3_2_0_1, f2436_done_r10_0_3_2_0_2, f2436_done_r10_0_3_2_0_3]
def f2436_state_r10_0_3_2_1 : CutState := ⟨14,[4624,2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,2066]),(false,[162,1058]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,1044,2068]),(false,[164,1060]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[])],2,11⟩
theorem f2436_children_r10_0_3_2_1 : frontier 4 6 f2436_state_r10_0_3_2_1 = [] := by decide +kernel
theorem f2436_done_r10_0_3_2_1 : cutEval 4 f2436_state_r10_0_3_2_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r10_0_3_2_1]
  rfl
def f2436_state_r10_0_3_2_2 : CutState := ⟨14,[2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[10242,10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r10_0_3_2_2 : frontier 4 1 f2436_state_r10_0_3_2_2 = [] := by decide +kernel
theorem f2436_done_r10_0_3_2_2 : cutEval 4 f2436_state_r10_0_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_3_2_2]
  rfl
def f2436_state_r10_0_3_2 : CutState := ⟨15,[2568,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4624]),(true,[8705,8706,8708,8736]),(true,[10242,10244,10272]),(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r10_0_3_2 : frontier 4 1 f2436_state_r10_0_3_2 = [f2436_state_r10_0_3_2_0, f2436_state_r10_0_3_2_1, f2436_state_r10_0_3_2_2] := by decide +kernel
theorem f2436_done_r10_0_3_2 : cutEval 4 f2436_state_r10_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_3_2]
  simp [f2436_done_r10_0_3_2_0, f2436_done_r10_0_3_2_1, f2436_done_r10_0_3_2_2]
def f2436_state_r10_0_3_3 : CutState := ⟨15,[2576,8464,2305,7,56,73,896,3200,12416,5376],[(true,[4609]),(true,[8705,8706,8708,8712,8736]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,4114]),(false,[2082]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,4116]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[2144])],3,11⟩
theorem f2436_children_r10_0_3_3 : frontier 4 4 f2436_state_r10_0_3_3 = [] := by decide +kernel
theorem f2436_done_r10_0_3_3 : cutEval 4 f2436_state_r10_0_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_3_3]
  rfl
def f2436_state_r10_0_3_4_0_0_0 : CutState := ⟨12,[10244,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[290]),(false,[2114]),(false,[140,268,524,1036,4108]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r10_0_3_4_0_0_0 : frontier 4 4 f2436_state_r10_0_3_4_0_0_0 = [] := by decide +kernel
theorem f2436_done_r10_0_3_4_0_0_0 : cutEval 4 f2436_state_r10_0_3_4_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_3_4_0_0_0]
  rfl
def f2436_state_r10_0_3_4_0_0_1 : CutState := ⟨12,[10248,8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,4108]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[2128]),(false,[352,8288])],0,11⟩
theorem f2436_children_r10_0_3_4_0_0_1 : frontier 4 5 f2436_state_r10_0_3_4_0_0_1 = [] := by decide +kernel
theorem f2436_done_r10_0_3_4_0_0_1 : cutEval 4 f2436_state_r10_0_3_4_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_3_4_0_0_1]
  rfl
def f2436_state_r10_0_3_4_0_0_2 : CutState := ⟨12,[8706,4609,2592,8464,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[162,290,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[1060,8228]),(false,[]),(false,[592,2128,4176]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r10_0_3_4_0_0_2 : frontier 4 1 f2436_state_r10_0_3_4_0_0_2 = [] := by decide +kernel
theorem f2436_done_r10_0_3_4_0_0_2 : cutEval 4 f2436_state_r10_0_3_4_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_3_4_0_0_2]
  rfl
end ShanDenseSearch
