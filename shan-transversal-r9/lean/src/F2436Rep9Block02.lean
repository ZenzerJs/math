import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_0_1_1_2_0_0 : CutState := ⟨11,[145,10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,2058]),(false,[530,4114]),(false,[2082]),(false,[2114]),(false,[140,268]),(false,[276,1044]),(false,[292,8228]),(false,[196,324,8260]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_0_0 : frontier 4 4 f2436_state_r9_0_0_1_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0_0 : cutEval 4 f2436_state_r9_0_0_1_1_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_0_1_1_2_0_0]
  rfl
def f2436_state_r9_0_0_1_1_2_0_1 : CutState := ⟨11,[529,10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,2058]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[292,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_0_1 : frontier 4 3 f2436_state_r9_0_0_1_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0_1 : cutEval 4 f2436_state_r9_0_0_1_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_0_1_1_2_0_1]
  rfl
def f2436_state_r9_0_0_1_1_2_0_2 : CutState := ⟨11,[1041,10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,2058]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268]),(false,[148,276]),(false,[292,8228]),(false,[324,8260]),(false,[208,592]),(false,[])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_0_2 : frontier 4 3 f2436_state_r9_0_0_1_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0_2 : cutEval 4 f2436_state_r9_0_0_1_1_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_0_1_1_2_0_2]
  rfl
def f2436_state_r9_0_0_1_1_2_0_3 : CutState := ⟨11,[4113,10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,2058]),(false,[530]),(false,[]),(false,[4162]),(false,[140,268]),(false,[148,276,1044]),(false,[292,8228]),(false,[196,324,8260]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_0_3 : frontier 4 1 f2436_state_r9_0_0_1_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0_3 : cutEval 4 f2436_state_r9_0_0_1_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_2_0_3]
  rfl
def f2436_state_r9_0_0_1_1_2_0_4 : CutState := ⟨11,[10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[292,8228]),(false,[196,324,8260]),(false,[208,592,1104]),(false,[])],0,11⟩
theorem f2436_children_r9_0_0_1_1_2_0_4 : frontier 4 1 f2436_state_r9_0_0_1_1_2_0_4 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0_4 : cutEval 4 f2436_state_r9_0_0_1_1_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_2_0_4]
  rfl
def f2436_state_r9_0_0_1_1_2_0 : CutState := ⟨12,[10256,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044]),(false,[292,8228]),(false,[196,324,8260]),(false,[208,592,1104]),(false,[])],0,11⟩
theorem f2436_children_r9_0_0_1_1_2_0 : frontier 4 1 f2436_state_r9_0_0_1_1_2_0 = [f2436_state_r9_0_0_1_1_2_0_0, f2436_state_r9_0_0_1_1_2_0_1, f2436_state_r9_0_0_1_1_2_0_2, f2436_state_r9_0_0_1_1_2_0_3, f2436_state_r9_0_0_1_1_2_0_4] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_0 : cutEval 4 f2436_state_r9_0_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_0_1_1_2_0]
  simp [f2436_done_r9_0_0_1_1_2_0_0, f2436_done_r9_0_0_1_1_2_0_1, f2436_done_r9_0_0_1_1_2_0_2, f2436_done_r9_0_0_1_1_2_0_3, f2436_done_r9_0_0_1_1_2_0_4]
def f2436_state_r9_0_0_1_1_2_1_0 : CutState := ⟨11,[145,10272,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,2058]),(false,[2066]),(false,[546]),(false,[2114]),(false,[140,268]),(false,[276,8212]),(false,[164,292]),(false,[196,8260]),(false,[]),(false,[224,608])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_1_0 : frontier 4 2 f2436_state_r9_0_0_1_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_1_0 : cutEval 4 f2436_state_r9_0_0_1_1_2_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_0_1_1_2_1_0]
  rfl
def f2436_state_r9_0_0_1_1_2_1_1 : CutState := ⟨11,[529,10272,9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[2058]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[268]),(false,[276,8212]),(false,[164,292,1060]),(false,[324,8260]),(false,[]),(false,[224,1120])],0,10⟩
theorem f2436_children_r9_0_0_1_1_2_1_1 : frontier 4 3 f2436_state_r9_0_0_1_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_0_1_1_2_1_1 : cutEval 4 f2436_state_r9_0_0_1_1_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_0_1_1_2_1_1]
  rfl
end ShanDenseSearch
