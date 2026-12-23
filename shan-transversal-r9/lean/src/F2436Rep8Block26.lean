import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_1_2_1_0_0 : CutState := ⟨12,[10248,9217,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[2066,4114]),(false,[2082,4130]),(false,[]),(false,[140,268,1036]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_2_1_0_0 : frontier 4 4 f2436_state_r8_0_1_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_0_0 : cutEval 4 f2436_state_r8_0_1_2_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_2_1_0_0]
  rfl
def f2436_state_r8_0_1_2_1_0_1 : CutState := ⟨12,[10256,9217,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[4114]),(false,[2082]),(false,[]),(false,[140,268,1036,8204]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[208,592,1104,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_1_2_1_0_1 : frontier 4 4 f2436_state_r8_0_1_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_0_1 : cutEval 4 f2436_state_r8_0_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_2_1_0_1]
  rfl
def f2436_state_r8_0_1_2_1_0_2 : CutState := ⟨12,[10272,9217,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[2066]),(false,[4130]),(false,[]),(false,[140,268,1036,8204]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[2128]),(false,[224,608,1120,4192])],0,11⟩
theorem f2436_children_r8_0_1_2_1_0_2 : frontier 4 4 f2436_state_r8_0_1_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_0_2 : cutEval 4 f2436_state_r8_0_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_1_2_1_0_2]
  rfl
def f2436_state_r8_0_1_2_1_0_3 : CutState := ⟨12,[9217,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_1_0_3 : frontier 4 1 f2436_state_r8_0_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_0_3 : cutEval 4 f2436_state_r8_0_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_0_3]
  rfl
def f2436_state_r8_0_1_2_1_0 : CutState := ⟨13,[9217,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[2066,4114]),(false,[2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_1_0 : frontier 4 1 f2436_state_r8_0_1_2_1_0 = [f2436_state_r8_0_1_2_1_0_0, f2436_state_r8_0_1_2_1_0_1, f2436_state_r8_0_1_2_1_0_2, f2436_state_r8_0_1_2_1_0_3] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_0 : cutEval 4 f2436_state_r8_0_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_0]
  simp [f2436_done_r8_0_1_2_1_0_0, f2436_done_r8_0_1_2_1_0_1, f2436_done_r8_0_1_2_1_0_2, f2436_done_r8_0_1_2_1_0_3]
def f2436_state_r8_0_1_2_1_1 : CutState := ⟨13,[9220,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[]),(false,[]),(false,[]),(false,[140,268]),(false,[]),(false,[]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_1_2_1_1 : frontier 4 1 f2436_state_r8_0_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_1 : cutEval 4 f2436_state_r8_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_1_2_1_1]
  rfl
def f2436_state_r8_0_1_2_1_2_0 : CutState := ⟨12,[10256,9224,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[4114]),(false,[2082]),(false,[2114,4162]),(false,[140,268]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[208,592,1104]),(false,[])],0,11⟩
theorem f2436_children_r8_0_1_2_1_2_0 : frontier 4 5 f2436_state_r8_0_1_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_2_0 : cutEval 4 f2436_state_r8_0_1_2_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_1_2_0]
  rfl
def f2436_state_r8_0_1_2_1_2_1 : CutState := ⟨12,[10272,9224,8706,4616,2564,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,2058]),(false,[2066]),(false,[4130]),(false,[2114,4162]),(false,[140,268]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r8_0_1_2_1_2_1 : frontier 4 5 f2436_state_r8_0_1_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_2_1_2_1 : cutEval 4 f2436_state_r8_0_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_2_1_2_1]
  rfl
end ShanDenseSearch
