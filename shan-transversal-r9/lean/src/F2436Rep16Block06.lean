import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block05
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_0_2_1_1 : CutState := ⟨12,[8720,4612,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r16_0_2_0_2_1_1 : frontier 4 3 f2436_state_r16_0_2_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_1_1 : cutEval 4 f2436_state_r16_0_2_0_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_0_2_1_1]
  rfl
def f2436_state_r16_0_2_0_2_1_2 : CutState := ⟨12,[8736,4612,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,1034,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r16_0_2_0_2_1_2 : frontier 4 3 f2436_state_r16_0_2_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_1_2 : cutEval 4 f2436_state_r16_0_2_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r16_0_2_0_2_1_2]
  rfl
def f2436_state_r16_0_2_0_2_1_3 : CutState := ⟨12,[4612,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_2_1_3 : frontier 4 1 f2436_state_r16_0_2_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_1_3 : cutEval 4 f2436_state_r16_0_2_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_2_1_3]
  rfl
def f2436_state_r16_0_2_0_2_1 : CutState := ⟨13,[4612,2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[4162]),(false,[140,1036]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_2_1 : frontier 4 1 f2436_state_r16_0_2_0_2_1 = [f2436_state_r16_0_2_0_2_1_0, f2436_state_r16_0_2_0_2_1_1, f2436_state_r16_0_2_0_2_1_2, f2436_state_r16_0_2_0_2_1_3] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_1 : cutEval 4 f2436_state_r16_0_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_2_1]
  simp [f2436_done_r16_0_2_0_2_1_0, f2436_done_r16_0_2_0_2_1_1, f2436_done_r16_0_2_0_2_1_2, f2436_done_r16_0_2_0_2_1_3]
def f2436_state_r16_0_2_0_2_2 : CutState := ⟨13,[2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r16_0_2_0_2_2 : frontier 4 1 f2436_state_r16_0_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_2_2 : cutEval 4 f2436_state_r16_0_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_2_2]
  rfl
def f2436_state_r16_0_2_0_2 : CutState := ⟨14,[2568,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612]),(true,[8706,8708,8720,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,1036,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r16_0_2_0_2 : frontier 4 1 f2436_state_r16_0_2_0_2 = [f2436_state_r16_0_2_0_2_0, f2436_state_r16_0_2_0_2_1, f2436_state_r16_0_2_0_2_2] := by decide +kernel
theorem f2436_done_r16_0_2_0_2 : cutEval 4 f2436_state_r16_0_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_2]
  simp [f2436_done_r16_0_2_0_2_0, f2436_done_r16_0_2_0_2_1, f2436_done_r16_0_2_0_2_2]
def f2436_state_r16_0_2_0_3_0 : CutState := ⟨13,[4610,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,8210]),(false,[2082]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,1044,4116]),(false,[548,2084,4132]),(false,[4164]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_3_0 : frontier 4 5 f2436_state_r16_0_2_0_3_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_0 : cutEval 4 f2436_state_r16_0_2_0_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_0_3_0]
  rfl
def f2436_state_r16_0_2_0_3_1_0 : CutState := ⟨12,[8706,4612,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058,4106]),(false,[146,1042,4114]),(false,[2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r16_0_2_0_3_1_0 : frontier 4 1 f2436_state_r16_0_2_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_1_0 : cutEval 4 f2436_state_r16_0_2_0_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_3_1_0]
  rfl
end ShanDenseSearch
