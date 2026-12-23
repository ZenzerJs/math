import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block03
import F2436Rep14Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_0 : CutState := ⟨15,[1537,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4612,4616]),(true,[8706,8708,8720,8736]),(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r14_0_2_0 : frontier 4 1 f2436_state_r14_0_2_0 = [f2436_state_r14_0_2_0_0, f2436_state_r14_0_2_0_1, f2436_state_r14_0_2_0_2, f2436_state_r14_0_2_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_0 : cutEval 4 f2436_state_r14_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_0]
  simp [f2436_done_r14_0_2_0_0, f2436_done_r14_0_2_0_1, f2436_done_r14_0_2_0_2, f2436_done_r14_0_2_0_3]
def f2436_state_r14_0_2_1_0_0_0_0 : CutState := ⟨11,[145,10244,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,2058,4106]),(false,[274,2066]),(false,[2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[1104,8272]),(false,[224,1120,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_0_0_0_0 : frontier 4 4 f2436_state_r14_0_2_1_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_0_0 : cutEval 4 f2436_state_r14_0_2_1_0_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_0_0_0]
  rfl
def f2436_state_r14_0_2_1_0_0_0_1 : CutState := ⟨11,[1041,10244,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,2058]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532]),(false,[548,1060]),(false,[]),(false,[208,8272]),(false,[224,1120,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_0_0_0_1 : frontier 4 4 f2436_state_r14_0_2_1_0_0_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_0_1 : cutEval 4 f2436_state_r14_0_2_1_0_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_1_0_0_0_1]
  rfl
def f2436_state_r14_0_2_1_0_0_0_2 : CutState := ⟨11,[8209,10244,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,2058,4106]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,1104]),(false,[224,1120,8288])],0,10⟩
theorem f2436_children_r14_0_2_1_0_0_0_2 : frontier 4 3 f2436_state_r14_0_2_1_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_0_2 : cutEval 4 f2436_state_r14_0_2_1_0_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_1_0_0_0_2]
  rfl
def f2436_state_r14_0_2_1_0_0_0_3 : CutState := ⟨11,[10244,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_0_0_0_3 : frontier 4 1 f2436_state_r14_0_2_1_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_0_3 : cutEval 4 f2436_state_r14_0_2_1_0_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_0_0_3]
  rfl
def f2436_state_r14_0_2_1_0_0_0 : CutState := ⟨12,[10244,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,4108]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,1104,8272]),(false,[224,1120,8288])],0,11⟩
theorem f2436_children_r14_0_2_1_0_0_0 : frontier 4 1 f2436_state_r14_0_2_1_0_0_0 = [f2436_state_r14_0_2_1_0_0_0_0, f2436_state_r14_0_2_1_0_0_0_1, f2436_state_r14_0_2_1_0_0_0_2, f2436_state_r14_0_2_1_0_0_0_3] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_0 : cutEval 4 f2436_state_r14_0_2_1_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_1_0_0_0]
  simp [f2436_done_r14_0_2_1_0_0_0_0, f2436_done_r14_0_2_1_0_0_0_1, f2436_done_r14_0_2_1_0_0_0_2, f2436_done_r14_0_2_1_0_0_0_3]
def f2436_state_r14_0_2_1_0_0_1 : CutState := ⟨12,[10256,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,2058,4106]),(false,[146,274,1042,4114]),(false,[290,2082]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[532,1044]),(false,[8228]),(false,[]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_0_2_1_0_0_1 : frontier 4 5 f2436_state_r14_0_2_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_1 : cutEval 4 f2436_state_r14_0_2_1_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_1_0_0_1]
  rfl
def f2436_state_r14_0_2_1_0_0_2 : CutState := ⟨12,[10272,8706,4609,1544,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,2058,4106]),(false,[274,2066]),(false,[162,290,1058,4130]),(false,[194,2114,4162]),(false,[140,2060,4108]),(false,[8212]),(false,[548,1060]),(false,[]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_0_2_1_0_0_2 : frontier 4 5 f2436_state_r14_0_2_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_1_0_0_2 : cutEval 4 f2436_state_r14_0_2_1_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_0_2_1_0_0_2]
  rfl
end ShanDenseSearch
