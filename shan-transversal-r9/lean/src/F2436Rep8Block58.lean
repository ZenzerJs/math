import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block55
import F2436Rep8Block56
import F2436Rep8Block57
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_2_3_2 : CutState := ⟨14,[8708,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_3_2 : frontier 4 1 f2436_state_r8_0_2_3_2 = [f2436_state_r8_0_2_3_2_0, f2436_state_r8_0_2_3_2_1, f2436_state_r8_0_2_3_2_2, f2436_state_r8_0_2_3_2_3, f2436_state_r8_0_2_3_2_4, f2436_state_r8_0_2_3_2_5] := by decide +kernel
theorem f2436_done_r8_0_2_3_2 : cutEval 4 f2436_state_r8_0_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_2]
  simp [f2436_done_r8_0_2_3_2_0, f2436_done_r8_0_2_3_2_1, f2436_done_r8_0_2_3_2_2, f2436_done_r8_0_2_3_2_3, f2436_done_r8_0_2_3_2_4, f2436_done_r8_0_2_3_2_5]
def f2436_state_r8_0_2_3_3 : CutState := ⟨14,[8736,4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[2144,4192])],2,11⟩
theorem f2436_children_r8_0_2_3_3 : frontier 4 6 f2436_state_r8_0_2_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_3 : cutEval 4 f2436_state_r8_0_2_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_2_3_3]
  rfl
def f2436_state_r8_0_2_3_4 : CutState := ⟨14,[4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_2_3_4 : frontier 4 1 f2436_state_r8_0_2_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_2_3_4 : cutEval 4 f2436_state_r8_0_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3_4]
  rfl
def f2436_state_r8_0_2_3 : CutState := ⟨15,[4624,2568,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,322,2114,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r8_0_2_3 : frontier 4 1 f2436_state_r8_0_2_3 = [f2436_state_r8_0_2_3_0, f2436_state_r8_0_2_3_1, f2436_state_r8_0_2_3_2, f2436_state_r8_0_2_3_3, f2436_state_r8_0_2_3_4] := by decide +kernel
theorem f2436_done_r8_0_2_3 : cutEval 4 f2436_state_r8_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_3]
  simp [f2436_done_r8_0_2_3_0, f2436_done_r8_0_2_3_1, f2436_done_r8_0_2_3_2, f2436_done_r8_0_2_3_3, f2436_done_r8_0_2_3_4]
def f2436_state_r8_0_2_4_0_0 : CutState := ⟨13,[9218,8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,4106]),(false,[146,530,2066,4114]),(false,[162,290,2082]),(false,[]),(false,[268,1036,4108,8204]),(false,[532,1044]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r8_0_2_4_0_0 : frontier 4 4 f2436_state_r8_0_2_4_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_0 : cutEval 4 f2436_state_r8_0_2_4_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_4_0_0]
  rfl
def f2436_state_r8_0_2_4_0_1 : CutState := ⟨13,[9220,8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[530,1042]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,268,4108]),(false,[148,532,2068,4116]),(false,[164,292,2084]),(false,[]),(false,[592,2128,4176]),(false,[2144])],1,11⟩
theorem f2436_children_r8_0_2_4_0_1 : frontier 4 4 f2436_state_r8_0_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_1 : cutEval 4 f2436_state_r8_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_2_4_0_1]
  rfl
def f2436_state_r8_0_2_4_0_2 : CutState := ⟨13,[9224,8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,266,4106]),(false,[530,1042,2066,4114]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,268,4108]),(false,[532,1044,2068,4116]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r8_0_2_4_0_2 : frontier 4 5 f2436_state_r8_0_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_2 : cutEval 4 f2436_state_r8_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_4_0_2]
  rfl
def f2436_state_r8_0_2_4_0_3 : CutState := ⟨13,[9232,8705,4640,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,1057]),(false,[266,1034,4106,8202]),(false,[146,530,2066,4114]),(false,[162,290,1058,8226]),(false,[8258]),(false,[268,1036,4108,8204]),(false,[148,532,2068,4116]),(false,[164,292,1060,8228]),(false,[8260]),(false,[592,2128,4176]),(false,[])],1,11⟩
theorem f2436_children_r8_0_2_4_0_3 : frontier 4 5 f2436_state_r8_0_2_4_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_4_0_3 : cutEval 4 f2436_state_r8_0_2_4_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_4_0_3]
  rfl
end ShanDenseSearch
