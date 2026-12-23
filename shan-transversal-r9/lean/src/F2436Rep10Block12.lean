import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block11
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_2_2_2_1_0_5 : CutState := ⟨11,[10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_2_2_2_1_0_5 : frontier 4 1 f2436_state_r10_0_2_2_2_1_0_5 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0_5 : cutEval 4 f2436_state_r10_0_2_2_2_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1_0_5]
  rfl
def f2436_state_r10_0_2_2_2_1_0 : CutState := ⟨12,[10244,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_2_2_2_1_0 : frontier 4 1 f2436_state_r10_0_2_2_2_1_0 = [f2436_state_r10_0_2_2_2_1_0_0, f2436_state_r10_0_2_2_2_1_0_1, f2436_state_r10_0_2_2_2_1_0_2, f2436_state_r10_0_2_2_2_1_0_3, f2436_state_r10_0_2_2_2_1_0_4, f2436_state_r10_0_2_2_2_1_0_5] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_0 : cutEval 4 f2436_state_r10_0_2_2_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1_0]
  simp [f2436_done_r10_0_2_2_2_1_0_0, f2436_done_r10_0_2_2_2_1_0_1, f2436_done_r10_0_2_2_2_1_0_2, f2436_done_r10_0_2_2_2_1_0_3, f2436_done_r10_0_2_2_2_1_0_4, f2436_done_r10_0_2_2_2_1_0_5]
def f2436_state_r10_0_2_2_2_1_1 : CutState := ⟨12,[10256,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[1044]),(false,[8228]),(false,[8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r10_0_2_2_2_1_1 : frontier 4 4 f2436_state_r10_0_2_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_1 : cutEval 4 f2436_state_r10_0_2_2_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_2_1_1]
  rfl
def f2436_state_r10_0_2_2_2_1_2 : CutState := ⟨12,[10272,8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,1034,4106]),(false,[2066]),(false,[162,1058,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[8212]),(false,[1060]),(false,[8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r10_0_2_2_2_1_2 : frontier 4 4 f2436_state_r10_0_2_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_2 : cutEval 4 f2436_state_r10_0_2_2_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_2_1_2]
  rfl
def f2436_state_r10_0_2_2_2_1_3 : CutState := ⟨12,[8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_2_1_3 : frontier 4 1 f2436_state_r10_0_2_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1_3 : cutEval 4 f2436_state_r10_0_2_2_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1_3]
  rfl
def f2436_state_r10_0_2_2_2_1 : CutState := ⟨13,[8706,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[1060,8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_2_1 : frontier 4 1 f2436_state_r10_0_2_2_2_1 = [f2436_state_r10_0_2_2_2_1_0, f2436_state_r10_0_2_2_2_1_1, f2436_state_r10_0_2_2_2_1_2, f2436_state_r10_0_2_2_2_1_3] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_1 : cutEval 4 f2436_state_r10_0_2_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_2_2_1]
  simp [f2436_done_r10_0_2_2_2_1_0, f2436_done_r10_0_2_2_2_1_1, f2436_done_r10_0_2_2_2_1_2, f2436_done_r10_0_2_2_2_1_3]
def f2436_state_r10_0_2_2_2_2 : CutState := ⟨13,[8720,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r10_0_2_2_2_2 : frontier 4 5 f2436_state_r10_0_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_2 : cutEval 4 f2436_state_r10_0_2_2_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_2_2_2]
  rfl
def f2436_state_r10_0_2_2_2_3 : CutState := ⟨13,[8736,4612,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_2_3 : frontier 4 5 f2436_state_r10_0_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_2_3 : cutEval 4 f2436_state_r10_0_2_2_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_2_2_3]
  rfl
end ShanDenseSearch
