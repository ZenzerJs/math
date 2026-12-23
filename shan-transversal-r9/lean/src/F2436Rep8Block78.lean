import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block75
import F2436Rep8Block76
import F2436Rep8Block77
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_3_3_3 : CutState := ⟨13,[9224,8736,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,2060]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r8_0_3_3_3_3 : frontier 4 4 f2436_state_r8_0_3_3_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_3_3 : cutEval 4 f2436_state_r8_0_3_3_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_3_3_3_3]
  rfl
def f2436_state_r8_0_3_3_3_4 : CutState := ⟨13,[9232,8736,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[]),(false,[322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[]),(false,[]),(false,[324,2116,4164,8260]),(false,[]),(false,[])],1,11⟩
theorem f2436_children_r8_0_3_3_3_4 : frontier 4 1 f2436_state_r8_0_3_3_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_3_4 : cutEval 4 f2436_state_r8_0_3_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_3_4]
  rfl
def f2436_state_r8_0_3_3_3_5 : CutState := ⟨13,[8736,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_3_3_5 : frontier 4 1 f2436_state_r8_0_3_3_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_3_5 : cutEval 4 f2436_state_r8_0_3_3_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_3_5]
  rfl
def f2436_state_r8_0_3_3_3 : CutState := ⟨14,[8736,4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10242,10244,10248]),(false,[145,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[1044,8212]),(false,[2084,4132]),(false,[196,324,2116,4164,8260]),(false,[1104]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_0_3_3_3 : frontier 4 1 f2436_state_r8_0_3_3_3 = [f2436_state_r8_0_3_3_3_0, f2436_state_r8_0_3_3_3_1, f2436_state_r8_0_3_3_3_2, f2436_state_r8_0_3_3_3_3, f2436_state_r8_0_3_3_3_4, f2436_state_r8_0_3_3_3_5] := by decide +kernel
theorem f2436_done_r8_0_3_3_3 : cutEval 4 f2436_state_r8_0_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_3]
  simp [f2436_done_r8_0_3_3_3_0, f2436_done_r8_0_3_3_3_1, f2436_done_r8_0_3_3_3_2, f2436_done_r8_0_3_3_3_3, f2436_done_r8_0_3_3_3_4, f2436_done_r8_0_3_3_3_5]
def f2436_state_r8_0_3_3_4 : CutState := ⟨14,[4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_3_3_4 : frontier 4 1 f2436_state_r8_0_3_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_3_3_4 : cutEval 4 f2436_state_r8_0_3_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3_4]
  rfl
def f2436_state_r8_0_3_3 : CutState := ⟨15,[4616,2576,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_3_3 : frontier 4 1 f2436_state_r8_0_3_3 = [f2436_state_r8_0_3_3_0, f2436_state_r8_0_3_3_1, f2436_state_r8_0_3_3_2, f2436_state_r8_0_3_3_3, f2436_state_r8_0_3_3_4] := by decide +kernel
theorem f2436_done_r8_0_3_3 : cutEval 4 f2436_state_r8_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_3]
  simp [f2436_done_r8_0_3_3_0, f2436_done_r8_0_3_3_1, f2436_done_r8_0_3_3_2, f2436_done_r8_0_3_3_3, f2436_done_r8_0_3_3_4]
def f2436_state_r8_0_3_4_0 : CutState := ⟨14,[8705,4640,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042,4114]),(false,[2082]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044,4116]),(false,[2084]),(false,[8260]),(false,[208,1104,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_0_3_4_0 : frontier 4 5 f2436_state_r8_0_3_4_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_4_0 : cutEval 4 f2436_state_r8_0_3_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_3_4_0]
  rfl
def f2436_state_r8_0_3_4_1 : CutState := ⟨14,[8706,4640,2576,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[146,1042,4114]),(false,[2082]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044]),(false,[]),(false,[8260]),(false,[208,1104,4176]),(false,[2144])],2,11⟩
theorem f2436_children_r8_0_3_4_1 : frontier 4 3 f2436_state_r8_0_3_4_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_4_1 : cutEval 4 f2436_state_r8_0_3_4_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_4_1]
  rfl
end ShanDenseSearch
