import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_3_1_2_2 : CutState := ⟨13,[9232,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274]),(false,[]),(false,[194,322,2114,8258]),(false,[268,1036,2060,4108]),(false,[148,4116]),(false,[548]),(false,[2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r8_0_3_1_2_2 : frontier 4 1 f2436_state_r8_0_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_2 : cutEval 4 f2436_state_r8_0_3_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_1_2_2]
  rfl
def f2436_state_r8_0_3_1_2_3_0 : CutState := ⟨12,[10242,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042]),(false,[]),(false,[194,322]),(false,[268,1036,2060,4108]),(false,[]),(false,[2084]),(false,[2116]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_1_2_3_0 : frontier 4 1 f2436_state_r8_0_3_1_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_0 : cutEval 4 f2436_state_r8_0_3_1_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_1_2_3_0]
  rfl
def f2436_state_r8_0_3_1_2_3_1_0 : CutState := ⟨11,[145,10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,266,1034,2058]),(false,[274,8210]),(false,[]),(false,[322,8258]),(false,[1036,4108]),(false,[1044]),(false,[548,4132]),(false,[4164]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r8_0_3_1_2_3_1_0 : frontier 4 1 f2436_state_r8_0_3_1_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1_0 : cutEval 4 f2436_state_r8_0_3_1_2_3_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_1_2_3_1_0]
  rfl
def f2436_state_r8_0_3_1_2_3_1_1 : CutState := ⟨11,[1041,10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[]),(false,[548,4132]),(false,[4164]),(false,[8272]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_1_2_3_1_1 : frontier 4 3 f2436_state_r8_0_3_1_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1_1 : cutEval 4 f2436_state_r8_0_3_1_2_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_1_2_3_1_1]
  rfl
def f2436_state_r8_0_3_1_2_3_1_2 : CutState := ⟨11,[4113,10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,266]),(false,[274,8210]),(false,[2082]),(false,[8258]),(false,[268,1036,4108]),(false,[1044]),(false,[548,4132]),(false,[4164]),(false,[1104,8272]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_1_2_3_1_2 : frontier 4 3 f2436_state_r8_0_3_1_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1_2 : cutEval 4 f2436_state_r8_0_3_1_2_3_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_1_2_3_1_2]
  rfl
def f2436_state_r8_0_3_1_2_3_1_3 : CutState := ⟨11,[8209,10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274]),(false,[2082]),(false,[322,2114,8258]),(false,[1036,4108]),(false,[1044]),(false,[548,4132]),(false,[4164]),(false,[1104]),(false,[608])],0,10⟩
theorem f2436_children_r8_0_3_1_2_3_1_3 : frontier 4 3 f2436_state_r8_0_3_1_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1_3 : cutEval 4 f2436_state_r8_0_3_1_2_3_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_1_2_3_1_3]
  rfl
def f2436_state_r8_0_3_1_2_3_1_4 : CutState := ⟨11,[10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[1044]),(false,[548,4132]),(false,[4164]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_1_2_3_1_4 : frontier 4 3 f2436_state_r8_0_3_1_2_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1_4 : cutEval 4 f2436_state_r8_0_3_1_2_3_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_3_1_2_3_1_4]
  rfl
def f2436_state_r8_0_3_1_2_3_1 : CutState := ⟨12,[10244,9248,8712,4610,2576,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,8210]),(false,[2082]),(false,[322,2114,8258]),(false,[268,1036,4108]),(false,[1044]),(false,[548,4132]),(false,[4164]),(false,[1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_0_3_1_2_3_1 : frontier 4 1 f2436_state_r8_0_3_1_2_3_1 = [f2436_state_r8_0_3_1_2_3_1_0, f2436_state_r8_0_3_1_2_3_1_1, f2436_state_r8_0_3_1_2_3_1_2, f2436_state_r8_0_3_1_2_3_1_3, f2436_state_r8_0_3_1_2_3_1_4] := by decide +kernel
theorem f2436_done_r8_0_3_1_2_3_1 : cutEval 4 f2436_state_r8_0_3_1_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_3_1_2_3_1]
  simp [f2436_done_r8_0_3_1_2_3_1_0, f2436_done_r8_0_3_1_2_3_1_1, f2436_done_r8_0_3_1_2_3_1_2, f2436_done_r8_0_3_1_2_3_1_3, f2436_done_r8_0_3_1_2_3_1_4]
end ShanDenseSearch
