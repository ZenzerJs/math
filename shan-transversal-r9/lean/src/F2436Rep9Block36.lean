import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block34
import F2436Rep9Block35
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_3_2_4 : CutState := ⟨13,[4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r9_0_2_3_2_4 : frontier 4 1 f2436_state_r9_0_2_3_2_4 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_2_4 : cutEval 4 f2436_state_r9_0_2_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_3_2_4]
  rfl
def f2436_state_r9_0_2_3_2 : CutState := ⟨14,[4612,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[10242,10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,8212]),(false,[2084]),(false,[196,324,2116,8260]),(false,[208,336,1104,8272]),(false,[2144])],2,11⟩
theorem f2436_children_r9_0_2_3_2 : frontier 4 1 f2436_state_r9_0_2_3_2 = [f2436_state_r9_0_2_3_2_0, f2436_state_r9_0_2_3_2_1, f2436_state_r9_0_2_3_2_2, f2436_state_r9_0_2_3_2_3, f2436_state_r9_0_2_3_2_4] := by decide +kernel
theorem f2436_done_r9_0_2_3_2 : cutEval 4 f2436_state_r9_0_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_3_2]
  simp [f2436_done_r9_0_2_3_2_0, f2436_done_r9_0_2_3_2_1, f2436_done_r9_0_2_3_2_2, f2436_done_r9_0_2_3_2_3, f2436_done_r9_0_2_3_2_4]
def f2436_state_r9_0_2_3_3_0_0 : CutState := ⟨12,[10242,9217,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042,4114]),(false,[546,4130]),(false,[194,322]),(false,[140,1036,2060]),(false,[276,8212]),(false,[2084]),(false,[324,8260]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_3_3_0_0 : frontier 4 4 f2436_state_r9_0_2_3_3_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_0_0 : cutEval 4 f2436_state_r9_0_2_3_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_2_3_3_0_0]
  rfl
def f2436_state_r9_0_2_3_3_0_1 : CutState := ⟨12,[10244,9217,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[274,8210]),(false,[2082]),(false,[322,8258]),(false,[140,1036]),(false,[148,276,1044,4116]),(false,[548,4132]),(false,[196,324]),(false,[208,1104]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_3_3_0_1 : frontier 4 5 f2436_state_r9_0_2_3_3_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_0_1 : cutEval 4 f2436_state_r9_0_2_3_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_3_3_0_1]
  rfl
def f2436_state_r9_0_2_3_3_0_2 : CutState := ⟨12,[10272,9217,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[274,8210]),(false,[546,4130]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[276,8212]),(false,[548,4132]),(false,[196,324,8260]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r9_0_2_3_3_0_2 : frontier 4 1 f2436_state_r9_0_2_3_3_0_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_0_2 : cutEval 4 f2436_state_r9_0_2_3_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_3_3_0_2]
  rfl
def f2436_state_r9_0_2_3_3_0_3 : CutState := ⟨12,[9217,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r9_0_2_3_3_0_3 : frontier 4 1 f2436_state_r9_0_2_3_3_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_0_3 : cutEval 4 f2436_state_r9_0_2_3_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_3_3_0_3]
  rfl
def f2436_state_r9_0_2_3_3_0 : CutState := ⟨13,[9217,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[146,274,1042,4114,8210]),(false,[546,2082,4130]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[148,276,1044,4116,8212]),(false,[548,2084,4132]),(false,[196,324,8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r9_0_2_3_3_0 : frontier 4 1 f2436_state_r9_0_2_3_3_0 = [f2436_state_r9_0_2_3_3_0_0, f2436_state_r9_0_2_3_3_0_1, f2436_state_r9_0_2_3_3_0_2, f2436_state_r9_0_2_3_3_0_3] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_0 : cutEval 4 f2436_state_r9_0_2_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_3_3_0]
  simp [f2436_done_r9_0_2_3_3_0_0, f2436_done_r9_0_2_3_3_0_1, f2436_done_r9_0_2_3_3_0_2, f2436_done_r9_0_2_3_3_0_3]
def f2436_state_r9_0_2_3_3_1 : CutState := ⟨13,[9218,4616,2576,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[146,274,4114]),(false,[546,2082,4130]),(false,[194,322,2114,4162]),(false,[140,1036,2060]),(false,[276,1044,8212]),(false,[548]),(false,[324,8260]),(false,[1104]),(false,[])],1,11⟩
theorem f2436_children_r9_0_2_3_3_1 : frontier 4 3 f2436_state_r9_0_2_3_3_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_3_3_1 : cutEval 4 f2436_state_r9_0_2_3_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_3_3_1]
  rfl
end ShanDenseSearch
