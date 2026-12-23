import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block58
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_2_4_0_4 : CutState := ⟨13,[9248,8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,4113]),(false,[161]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042]),(false,[162,290,2082]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044]),(false,[164,292,2084]),(false,[8260]),(false,[592]),(false,[2144])],1,11⟩
theorem f2436_children_r8_0_2_4_0_4 : frontier 4 5 f2436_state_r8_0_2_4_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_4 : cutEval 4 f2436_state_r8_0_2_4_0_4 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_4_0_4]
  rfl
def f2436_state_r8_0_2_4_0_5 : CutState := ⟨13,[8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_0_2_4_0_5 : frontier 4 1 f2436_state_r8_0_2_4_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_5 : cutEval 4 f2436_state_r8_0_2_4_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_4_0_5]
  rfl
def f2436_state_r8_0_2_4_0 : CutState := ⟨14,[8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[146,530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,268,1036,4108,8204]),(false,[148,532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_0_2_4_0 : frontier 4 1 f2436_state_r8_0_2_4_0 = [f2436_state_r8_0_2_4_0_0, f2436_state_r8_0_2_4_0_1, f2436_state_r8_0_2_4_0_2, f2436_state_r8_0_2_4_0_3, f2436_state_r8_0_2_4_0_4, f2436_state_r8_0_2_4_0_5] := by decide +kernel
theorem f2436_done_r8_0_2_4_0 : cutEval 4 f2436_state_r8_0_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_4_0]
  simp [f2436_done_r8_0_2_4_0_0, f2436_done_r8_0_2_4_0_1, f2436_done_r8_0_2_4_0_2, f2436_done_r8_0_2_4_0_3, f2436_done_r8_0_2_4_0_4, f2436_done_r8_0_2_4_0_5]
def f2436_state_r8_0_2_4_1_0_0 : CutState := ⟨12,[10244,9217,8706,4640,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[2066]),(false,[290,2082]),(false,[322]),(false,[140,268,1036,4108]),(false,[532,1044]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_2_4_1_0_0 : frontier 4 4 f2436_state_r8_0_2_4_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_1_0_0 : cutEval 4 f2436_state_r8_0_2_4_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_4_1_0_0]
  rfl
def f2436_state_r8_0_2_4_1_0_1 : CutState := ⟨12,[10256,9217,8706,4640,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,1042,4114]),(false,[290,2082]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[8228]),(false,[8260]),(false,[592,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_2_4_1_0_1 : frontier 4 5 f2436_state_r8_0_2_4_1_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_1_0_1 : cutEval 4 f2436_state_r8_0_2_4_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_4_1_0_1]
  rfl
def f2436_state_r8_0_2_4_1_0_2 : CutState := ⟨12,[10272,9217,8706,4640,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[2066]),(false,[162,290,1058]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[1060]),(false,[8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r8_0_2_4_1_0_2 : frontier 4 1 f2436_state_r8_0_2_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_1_0_2 : cutEval 4 f2436_state_r8_0_2_4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_4_1_0_2]
  rfl
def f2436_state_r8_0_2_4_1_0_3 : CutState := ⟨12,[9217,8706,4640,2568,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r8_0_2_4_1_0_3 : frontier 4 1 f2436_state_r8_0_2_4_1_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_1_0_3 : cutEval 4 f2436_state_r8_0_2_4_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_4_1_0_3]
  rfl
def f2436_state_r8_0_2_4_1_0 : CutState := ⟨13,[9217,8706,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[532,1044]),(false,[1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r8_0_2_4_1_0 : frontier 4 1 f2436_state_r8_0_2_4_1_0 = [f2436_state_r8_0_2_4_1_0_0, f2436_state_r8_0_2_4_1_0_1, f2436_state_r8_0_2_4_1_0_2, f2436_state_r8_0_2_4_1_0_3] := by decide +kernel
theorem f2436_done_r8_0_2_4_1_0 : cutEval 4 f2436_state_r8_0_2_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_4_1_0]
  simp [f2436_done_r8_0_2_4_1_0_0, f2436_done_r8_0_2_4_1_0_1, f2436_done_r8_0_2_4_1_0_2, f2436_done_r8_0_2_4_1_0_3]
end ShanDenseSearch
