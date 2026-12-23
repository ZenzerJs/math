import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block18
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_2_3_2_0_2 : CutState := ⟨12,[10272,9217,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[8210]),(false,[546,1058]),(false,[8258]),(false,[140,1036,2060]),(false,[276,2068]),(false,[164,292,1060,4132]),(false,[196,324]),(false,[]),(false,[224,1120])],0,11⟩
theorem f2436_children_r1_0_2_3_2_0_2 : frontier 4 5 f2436_state_r1_0_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_0_2 : cutEval 4 f2436_state_r1_0_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_2_3_2_0_2]
  rfl
def f2436_state_r1_0_2_3_2_0_3 : CutState := ⟨12,[9217,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r1_0_2_3_2_0_3 : frontier 4 1 f2436_state_r1_0_2_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_0_3 : cutEval 4 f2436_state_r1_0_2_3_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_2_0_3]
  rfl
def f2436_state_r1_0_2_3_2_0 : CutState := ⟨13,[9217,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r1_0_2_3_2_0 : frontier 4 1 f2436_state_r1_0_2_3_2_0 = [f2436_state_r1_0_2_3_2_0_0, f2436_state_r1_0_2_3_2_0_1, f2436_state_r1_0_2_3_2_0_2, f2436_state_r1_0_2_3_2_0_3] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_0 : cutEval 4 f2436_state_r1_0_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_2_0]
  simp [f2436_done_r1_0_2_3_2_0_0, f2436_done_r1_0_2_3_2_0_1, f2436_done_r1_0_2_3_2_0_2, f2436_done_r1_0_2_3_2_0_3]
def f2436_state_r1_0_2_3_2_1 : CutState := ⟨13,[9218,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036,2060]),(false,[276,1044]),(false,[292,1060]),(false,[324]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r1_0_2_3_2_1 : frontier 4 2 f2436_state_r1_0_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_1 : cutEval 4 f2436_state_r1_0_2_3_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r1_0_2_3_2_1]
  rfl
def f2436_state_r1_0_2_3_2_2 : CutState := ⟨13,[9232,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[292,1060]),(false,[324,2116,4164]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r1_0_2_3_2_2 : frontier 4 3 f2436_state_r1_0_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_2 : cutEval 4 f2436_state_r1_0_2_3_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_2_3_2_2]
  rfl
def f2436_state_r1_0_2_3_2_3 : CutState := ⟨13,[9248,8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060]),(false,[276,1044]),(false,[164,292,2084,4132]),(false,[324,2116,4164]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r1_0_2_3_2_3 : frontier 4 4 f2436_state_r1_0_2_3_2_3 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_3 : cutEval 4 f2436_state_r1_0_2_3_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_0_2_3_2_3]
  rfl
def f2436_state_r1_0_2_3_2_4 : CutState := ⟨13,[8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_2_3_2_4 : frontier 4 1 f2436_state_r1_0_2_3_2_4 = [] := by decide +kernel
theorem f2436_done_r1_0_2_3_2_4 : cutEval 4 f2436_state_r1_0_2_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_2_4]
  rfl
def f2436_state_r1_0_2_3_2 : CutState := ⟨14,[8708,4616,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_0_2_3_2 : frontier 4 1 f2436_state_r1_0_2_3_2 = [f2436_state_r1_0_2_3_2_0, f2436_state_r1_0_2_3_2_1, f2436_state_r1_0_2_3_2_2, f2436_state_r1_0_2_3_2_3, f2436_state_r1_0_2_3_2_4] := by decide +kernel
theorem f2436_done_r1_0_2_3_2 : cutEval 4 f2436_state_r1_0_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_2_3_2]
  simp [f2436_done_r1_0_2_3_2_0, f2436_done_r1_0_2_3_2_1, f2436_done_r1_0_2_3_2_2, f2436_done_r1_0_2_3_2_3, f2436_done_r1_0_2_3_2_4]
end ShanDenseSearch
