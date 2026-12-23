import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block52
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_2_2_2_2 : CutState := ⟨13,[9224,8720,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_2_2_2 : frontier 4 6 f2436_state_r8_0_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_2_2 : cutEval 4 f2436_state_r8_0_2_2_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_2_2_2_2]
  rfl
def f2436_state_r8_0_2_2_2_3 : CutState := ⟨13,[9248,8720,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[266,1034,4106,8202]),(false,[1042]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044]),(false,[]),(false,[196,324,2116,8260]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_2_2_2_3 : frontier 4 1 f2436_state_r8_0_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_2_3 : cutEval 4 f2436_state_r8_0_2_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_2_2_3]
  rfl
def f2436_state_r8_0_2_2_2_4 : CutState := ⟨13,[8720,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r8_0_2_2_2_4 : frontier 4 1 f2436_state_r8_0_2_2_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_2_4 : cutEval 4 f2436_state_r8_0_2_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_2_2_4]
  rfl
def f2436_state_r8_0_2_2_2 : CutState := ⟨14,[8720,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r8_0_2_2_2 : frontier 4 1 f2436_state_r8_0_2_2_2 = [f2436_state_r8_0_2_2_2_0, f2436_state_r8_0_2_2_2_1, f2436_state_r8_0_2_2_2_2, f2436_state_r8_0_2_2_2_3, f2436_state_r8_0_2_2_2_4] := by decide +kernel
theorem f2436_done_r8_0_2_2_2 : cutEval 4 f2436_state_r8_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_2_2]
  simp [f2436_done_r8_0_2_2_2_0, f2436_done_r8_0_2_2_2_1, f2436_done_r8_0_2_2_2_2, f2436_done_r8_0_2_2_2_3, f2436_done_r8_0_2_2_2_4]
def f2436_state_r8_0_2_2_3_0 : CutState := ⟨13,[9217,8736,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,8260]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_2_3_0 : frontier 4 5 f2436_state_r8_0_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_3_0 : cutEval 4 f2436_state_r8_0_2_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_2_2_3_0]
  rfl
def f2436_state_r8_0_2_2_3_1 : CutState := ⟨13,[9220,8736,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[530,1042]),(false,[162,1058]),(false,[]),(false,[140,268]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r8_0_2_2_3_1 : frontier 4 1 f2436_state_r8_0_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_3_1 : cutEval 4 f2436_state_r8_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_2_3_1]
  rfl
def f2436_state_r8_0_2_2_3_2 : CutState := ⟨13,[9224,8736,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[530,1042]),(false,[1058,2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r8_0_2_2_3_2 : frontier 4 6 f2436_state_r8_0_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_3_2 : cutEval 4 f2436_state_r8_0_2_2_3_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_2_2_3_2]
  rfl
def f2436_state_r8_0_2_2_3_3 : CutState := ⟨13,[9232,8736,4612,2568,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[266,1034,4106,8202]),(false,[530]),(false,[1058]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[]),(false,[164,292,1060]),(false,[196,324,2116,8260]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r8_0_2_2_3_3 : frontier 4 1 f2436_state_r8_0_2_2_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_2_2_3_3 : cutEval 4 f2436_state_r8_0_2_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_2_2_3_3]
  rfl
end ShanDenseSearch
