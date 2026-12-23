import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_0_2_2_1_1_2_1 : CutState := ⟨11,[4113,10272,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128,8272]),(false,[1120])],0,10⟩
theorem f2436_children_r14_0_2_2_1_1_2_1 : frontier 4 4 f2436_state_r14_0_2_2_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_2_1 : cutEval 4 f2436_state_r14_0_2_2_1_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_2_1_1_2_1]
  rfl
def f2436_state_r14_0_2_2_1_1_2_2 : CutState := ⟨11,[8209,10272,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[]),(false,[1058]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[2128]),(false,[1120])],0,10⟩
theorem f2436_children_r14_0_2_2_1_1_2_2 : frontier 4 3 f2436_state_r14_0_2_2_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_2_2 : cutEval 4 f2436_state_r14_0_2_2_1_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r14_0_2_2_1_1_2_2]
  rfl
def f2436_state_r14_0_2_2_1_1_2_3 : CutState := ⟨11,[10272,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128,8272]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_2_1_1_2_3 : frontier 4 4 f2436_state_r14_0_2_2_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_2_3 : cutEval 4 f2436_state_r14_0_2_2_1_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_0_2_2_1_1_2_3]
  rfl
def f2436_state_r14_0_2_2_1_1_2 : CutState := ⟨12,[10272,8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[336,2128,8272]),(false,[1120])],0,11⟩
theorem f2436_children_r14_0_2_2_1_1_2 : frontier 4 1 f2436_state_r14_0_2_2_1_1_2 = [f2436_state_r14_0_2_2_1_1_2_0, f2436_state_r14_0_2_2_1_1_2_1, f2436_state_r14_0_2_2_1_1_2_2, f2436_state_r14_0_2_2_1_1_2_3] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_2 : cutEval 4 f2436_state_r14_0_2_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_1_2]
  simp [f2436_done_r14_0_2_2_1_1_2_0, f2436_done_r14_0_2_2_1_1_2_1, f2436_done_r14_0_2_2_1_1_2_2, f2436_done_r14_0_2_2_1_1_2_3]
def f2436_state_r14_0_2_2_1_1_3 : CutState := ⟨12,[8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_2_1_1_3 : frontier 4 1 f2436_state_r14_0_2_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1_3 : cutEval 4 f2436_state_r14_0_2_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_1_3]
  rfl
def f2436_state_r14_0_2_2_1_1 : CutState := ⟨13,[8708,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[8210]),(false,[1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_0_2_2_1_1 : frontier 4 1 f2436_state_r14_0_2_2_1_1 = [f2436_state_r14_0_2_2_1_1_0, f2436_state_r14_0_2_2_1_1_1, f2436_state_r14_0_2_2_1_1_2, f2436_state_r14_0_2_2_1_1_3] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_1 : cutEval 4 f2436_state_r14_0_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_1]
  simp [f2436_done_r14_0_2_2_1_1_0, f2436_done_r14_0_2_2_1_1_1, f2436_done_r14_0_2_2_1_1_2, f2436_done_r14_0_2_2_1_1_3]
def f2436_state_r14_0_2_2_1_2 : CutState := ⟨13,[8736,4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[162,1058]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,1060,4132]),(false,[2116,4164]),(false,[8272]),(false,[1120])],1,11⟩
theorem f2436_children_r14_0_2_2_1_2 : frontier 4 2 f2436_state_r14_0_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_2 : cutEval 4 f2436_state_r14_0_2_2_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r14_0_2_2_1_2]
  rfl
def f2436_state_r14_0_2_2_1_3 : CutState := ⟨13,[4610,1552,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256,10272]),(false,[145,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,274,2066,8210]),(false,[162,1058,8226]),(false,[194,322,2114,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,548,1060,4132]),(false,[2116,4164]),(false,[208,336,2128,8272]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r14_0_2_2_1_3 : frontier 4 1 f2436_state_r14_0_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r14_0_2_2_1_3 : cutEval 4 f2436_state_r14_0_2_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_0_2_2_1_3]
  rfl
end ShanDenseSearch
