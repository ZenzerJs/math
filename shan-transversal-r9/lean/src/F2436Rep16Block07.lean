import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep16Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r16_0_2_0_3_1_1 : CutState := ⟨12,[8736,4612,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[1042]),(false,[2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[2084]),(false,[196]),(false,[1104,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r16_0_2_0_3_1_1 : frontier 4 5 f2436_state_r16_0_2_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_1_1 : cutEval 4 f2436_state_r16_0_2_0_3_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_0_3_1_1]
  rfl
def f2436_state_r16_0_2_0_3_1_2 : CutState := ⟨12,[4612,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_3_1_2 : frontier 4 1 f2436_state_r16_0_2_0_3_1_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_1_2 : cutEval 4 f2436_state_r16_0_2_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_3_1_2]
  rfl
def f2436_state_r16_0_2_0_3_1 : CutState := ⟨13,[4612,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196]),(false,[208,336,1104,8272]),(false,[2144])],1,11⟩
theorem f2436_children_r16_0_2_0_3_1 : frontier 4 1 f2436_state_r16_0_2_0_3_1 = [f2436_state_r16_0_2_0_3_1_0, f2436_state_r16_0_2_0_3_1_1, f2436_state_r16_0_2_0_3_1_2] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_1 : cutEval 4 f2436_state_r16_0_2_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_3_1]
  simp [f2436_done_r16_0_2_0_3_1_0, f2436_done_r16_0_2_0_3_1_1, f2436_done_r16_0_2_0_3_1_2]
def f2436_state_r16_0_2_0_3_2 : CutState := ⟨13,[4616,2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,4162]),(false,[140,1036,2060]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,4164]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r16_0_2_0_3_2 : frontier 4 2 f2436_state_r16_0_2_0_3_2 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_2 : cutEval 4 f2436_state_r16_0_2_0_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r16_0_2_0_3_2]
  rfl
def f2436_state_r16_0_2_0_3_3 : CutState := ⟨13,[2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r16_0_2_0_3_3 : frontier 4 1 f2436_state_r16_0_2_0_3_3 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_3_3 : cutEval 4 f2436_state_r16_0_2_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_3_3]
  rfl
def f2436_state_r16_0_2_0_3 : CutState := ⟨14,[2576,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8736]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r16_0_2_0_3 : frontier 4 1 f2436_state_r16_0_2_0_3 = [f2436_state_r16_0_2_0_3_0, f2436_state_r16_0_2_0_3_1, f2436_state_r16_0_2_0_3_2, f2436_state_r16_0_2_0_3_3] := by decide +kernel
theorem f2436_done_r16_0_2_0_3 : cutEval 4 f2436_state_r16_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r16_0_2_0_3]
  simp [f2436_done_r16_0_2_0_3_0, f2436_done_r16_0_2_0_3_1, f2436_done_r16_0_2_0_3_2, f2436_done_r16_0_2_0_3_3]
def f2436_state_r16_0_2_0_4_0 : CutState := ⟨13,[4610,2592,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_0_4_0 : frontier 4 5 f2436_state_r16_0_2_0_4_0 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_4_0 : cutEval 4 f2436_state_r16_0_2_0_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r16_0_2_0_4_0]
  rfl
def f2436_state_r16_0_2_0_4_1 : CutState := ⟨13,[4612,2592,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8706,8720]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[2068]),(false,[164,292,1060,8228]),(false,[196]),(false,[2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r16_0_2_0_4_1 : frontier 4 6 f2436_state_r16_0_2_0_4_1 = [] := by decide +kernel
theorem f2436_done_r16_0_2_0_4_1 : cutEval 4 f2436_state_r16_0_2_0_4_1 = false := by
  rw [← frontier_correct 4 6, f2436_children_r16_0_2_0_4_1]
  rfl
end ShanDenseSearch
