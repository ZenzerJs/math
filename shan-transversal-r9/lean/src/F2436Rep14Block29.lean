import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block27
import F2436Rep14Block28
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_3_1_3 : CutState := ⟨13,[4610,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_3_1_3 : frontier 4 1 f2436_state_r14_0_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_1_3 : cutEval 4 f2436_state_r14_0_2_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_1_3]
  rfl
def f2436_state_r14_0_2_3_1 : CutState := ⟨14,[4610,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720]),(true,[10242,10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,8210]),(false,[162,290,2082,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[224,352,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_3_1 : frontier 4 1 f2436_state_r14_0_2_3_1 = [f2436_state_r14_0_2_3_1_0, f2436_state_r14_0_2_3_1_1, f2436_state_r14_0_2_3_1_2, f2436_state_r14_0_2_3_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_3_1 : cutEval 4 f2436_state_r14_0_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_1]
  simp [f2436_done_r14_0_2_3_1_0, f2436_done_r14_0_2_3_1_1, f2436_done_r14_0_2_3_1_2, f2436_done_r14_0_2_3_1_3]
def f2436_state_r14_0_2_3_2_0_0 : CutState := ⟨12,[10242,8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,4106]),(false,[146,530,1042,4114]),(false,[162,4130]),(false,[]),(false,[140,1036,2060]),(false,[8212]),(false,[2084,8228]),(false,[8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_0_0 : frontier 4 4 f2436_state_r14_0_2_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0_0 : cutEval 4 f2436_state_r14_0_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_3_2_0_0]
  rfl
def f2436_state_r14_0_2_3_2_0_1 : CutState := ⟨12,[10244,8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,1044]),(false,[164,292]),(false,[]),(false,[1104,8272]),(false,[224,352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_0_1 : frontier 4 1 f2436_state_r14_0_2_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0_1 : cutEval 4 f2436_state_r14_0_2_3_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_0_1]
  rfl
def f2436_state_r14_0_2_3_2_0_2 : CutState := ⟨12,[10256,8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[2082]),(false,[]),(false,[140,1036,2060]),(false,[148,1044]),(false,[2084,8228]),(false,[8260]),(false,[1104]),(false,[352,2144,8288])],0,11⟩
theorem f2436_children_r14_0_2_3_2_0_2 : frontier 4 3 f2436_state_r14_0_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0_2 : cutEval 4 f2436_state_r14_0_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_3_2_0_2]
  rfl
def f2436_state_r14_0_2_3_2_0_3 : CutState := ⟨12,[10272,8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[162,4130]),(false,[]),(false,[140,1036,2060]),(false,[8212]),(false,[164,292]),(false,[8260]),(false,[8272]),(false,[224,352])],0,11⟩
theorem f2436_children_r14_0_2_3_2_0_3 : frontier 4 1 f2436_state_r14_0_2_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0_3 : cutEval 4 f2436_state_r14_0_2_3_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_0_3]
  rfl
def f2436_state_r14_0_2_3_2_0_4 : CutState := ⟨12,[8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,1044,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],1,11⟩
theorem f2436_children_r14_0_2_3_2_0_4 : frontier 4 1 f2436_state_r14_0_2_3_2_0_4 = [] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0_4 : cutEval 4 f2436_state_r14_0_2_3_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_0_4]
  rfl
def f2436_state_r14_0_2_3_2_0 : CutState := ⟨13,[8705,4612,1568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,4114]),(false,[162,2082,4130]),(false,[]),(false,[140,1036,2060]),(false,[148,1044,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[1104,8272]),(false,[224,352,2144,8288])],1,11⟩
theorem f2436_children_r14_0_2_3_2_0 : frontier 4 1 f2436_state_r14_0_2_3_2_0 = [f2436_state_r14_0_2_3_2_0_0, f2436_state_r14_0_2_3_2_0_1, f2436_state_r14_0_2_3_2_0_2, f2436_state_r14_0_2_3_2_0_3, f2436_state_r14_0_2_3_2_0_4] := by decide +kernel
theorem f2436_done_r14_0_2_3_2_0 : cutEval 4 f2436_state_r14_0_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_3_2_0]
  simp [f2436_done_r14_0_2_3_2_0_0, f2436_done_r14_0_2_3_2_0_1, f2436_done_r14_0_2_3_2_0_2, f2436_done_r14_0_2_3_2_0_3, f2436_done_r14_0_2_3_2_0_4]
end ShanDenseSearch
