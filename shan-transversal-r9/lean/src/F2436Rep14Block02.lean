import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_0_0_1_3 : CutState := ⟨12,[8720,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_0_1_3 : frontier 4 1 f2436_state_r14_0_2_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_1_3 : cutEval 4 f2436_state_r14_0_2_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_1_3]
  rfl
def f2436_state_r14_0_2_0_0_1 : CutState := ⟨13,[8720,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_0_0_1 : frontier 4 1 f2436_state_r14_0_2_0_0_1 = [f2436_state_r14_0_2_0_0_1_0, f2436_state_r14_0_2_0_0_1_1, f2436_state_r14_0_2_0_0_1_2, f2436_state_r14_0_2_0_0_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_1 : cutEval 4 f2436_state_r14_0_2_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_1]
  simp [f2436_done_r14_0_2_0_0_1_0, f2436_done_r14_0_2_0_0_1_1, f2436_done_r14_0_2_0_0_1_2, f2436_done_r14_0_2_0_0_1_3]
def f2436_state_r14_0_2_0_0_2_0 : CutState := ⟨12,[10242,8736,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,1034]),(false,[1042]),(false,[162,290,1058]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[2084]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_0_2_0 : frontier 4 1 f2436_state_r14_0_2_0_0_2_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_2_0 : cutEval 4 f2436_state_r14_0_2_0_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_2_0]
  rfl
def f2436_state_r14_0_2_0_0_2_1 : CutState := ⟨12,[10244,8736,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[290,2082]),(false,[]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,1060,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_0_2_1 : frontier 4 4 f2436_state_r14_0_2_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_2_1 : cutEval 4 f2436_state_r14_0_2_0_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_0_0_2_1]
  rfl
def f2436_state_r14_0_2_0_0_2_2 : CutState := ⟨12,[10256,8736,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,4129]),(false,[138,1034,2058]),(false,[1042]),(false,[290,2082]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[2084]),(false,[4164]),(false,[1104]),(false,[352,2144])],0,11⟩
theorem f2436_children_r14_0_2_0_0_2_2 : frontier 4 5 f2436_state_r14_0_2_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_2_2 : cutEval 4 f2436_state_r14_0_2_0_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_0_0_2_2]
  rfl
def f2436_state_r14_0_2_0_0_2_3 : CutState := ⟨12,[8736,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r14_0_2_0_0_2_3 : frontier 4 1 f2436_state_r14_0_2_0_0_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_2_3 : cutEval 4 f2436_state_r14_0_2_0_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_2_3]
  rfl
def f2436_state_r14_0_2_0_0_2 : CutState := ⟨13,[8736,4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161,4129]),(false,[138,1034,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r14_0_2_0_0_2 : frontier 4 1 f2436_state_r14_0_2_0_0_2 = [f2436_state_r14_0_2_0_0_2_0, f2436_state_r14_0_2_0_0_2_1, f2436_state_r14_0_2_0_0_2_2, f2436_state_r14_0_2_0_0_2_3] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_2 : cutEval 4 f2436_state_r14_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_2]
  simp [f2436_done_r14_0_2_0_0_2_0, f2436_done_r14_0_2_0_0_2_1, f2436_done_r14_0_2_0_0_2_2, f2436_done_r14_0_2_0_0_2_3]
def f2436_state_r14_0_2_0_0_3 : CutState := ⟨13,[4610,1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,1034,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r14_0_2_0_0_3 : frontier 4 1 f2436_state_r14_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_0_0_3 : cutEval 4 f2436_state_r14_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0_0_3]
  rfl
end ShanDenseSearch
