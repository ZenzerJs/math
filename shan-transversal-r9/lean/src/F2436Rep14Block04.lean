import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block03
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_0_1_2_1 : CutState := ⟨12,[10244,8736,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[1044]),(false,[164,292,1060]),(false,[196]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_1_2_1 : frontier 4 1 f2436_state_r14_0_2_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_2_1 : cutEval 4 f2436_state_r14_0_2_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_2_1]
  rfl
def f2436_state_r14_0_2_0_1_2_2 : CutState := ⟨12,[10256,8736,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[2082]),(false,[4162]),(false,[140,1036,2060]),(false,[1044]),(false,[292,2084]),(false,[196]),(false,[1104]),(false,[352,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_1_2_2 : frontier 4 4 f2436_state_r14_0_2_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_2_2 : cutEval 4 f2436_state_r14_0_2_0_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_1_2_2]
  rfl
def f2436_state_r14_0_2_0_1_2_3 : CutState := ⟨12,[8736,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r14_0_2_0_1_2_3 : frontier 4 1 f2436_state_r14_0_2_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_2_3 : cutEval 4 f2436_state_r14_0_2_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_2_3]
  rfl
def f2436_state_r14_0_2_0_1_2 : CutState := ⟨13,[8736,4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r14_0_2_0_1_2 : frontier 4 1 f2436_state_r14_0_2_0_1_2 = [f2436_state_r14_0_2_0_1_2_0, f2436_state_r14_0_2_0_1_2_1, f2436_state_r14_0_2_0_1_2_2, f2436_state_r14_0_2_0_1_2_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_2 : cutEval 4 f2436_state_r14_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_2]
  simp [f2436_done_r14_0_2_0_1_2_0, f2436_done_r14_0_2_0_1_2_1, f2436_done_r14_0_2_0_1_2_2, f2436_done_r14_0_2_0_1_2_3]
def f2436_state_r14_0_2_0_1_3 : CutState := ⟨13,[4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_0_1_3 : frontier 4 1 f2436_state_r14_0_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_1_3 : cutEval 4 f2436_state_r14_0_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1_3]
  rfl
def f2436_state_r14_0_2_0_1 : CutState := ⟨14,[4612,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_0_1 : frontier 4 1 f2436_state_r14_0_2_0_1 = [f2436_state_r14_0_2_0_1_0, f2436_state_r14_0_2_0_1_1, f2436_state_r14_0_2_0_1_2, f2436_state_r14_0_2_0_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_1 : cutEval 4 f2436_state_r14_0_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_1]
  simp [f2436_done_r14_0_2_0_1_0, f2436_done_r14_0_2_0_1_1, f2436_done_r14_0_2_0_1_2, f2436_done_r14_0_2_0_1_3]
def f2436_state_r14_0_2_0_2 : CutState := ⟨14,[4616,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,1036,2060]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r14_0_2_0_2 : frontier 4 3 f2436_state_r14_0_2_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_2 : cutEval 4 f2436_state_r14_0_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_0_2]
  rfl
def f2436_state_r14_0_2_0_3 : CutState := ⟨14,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r14_0_2_0_3 : frontier 4 1 f2436_state_r14_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_3 : cutEval 4 f2436_state_r14_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_3]
  rfl
end ShanDenseSearch
