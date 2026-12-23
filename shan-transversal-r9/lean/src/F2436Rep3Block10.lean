import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_1_1_3_0_1 : CutState := ⟨12,[10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_1_1_3_0_1 : frontier 4 1 f2436_state_r3_0_1_1_3_0_1 = [f2436_state_r3_0_1_1_3_0_1_0, f2436_state_r3_0_1_1_3_0_1_1, f2436_state_r3_0_1_1_3_0_1_2, f2436_state_r3_0_1_1_3_0_1_3, f2436_state_r3_0_1_1_3_0_1_4] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1 : cutEval 4 f2436_state_r3_0_1_1_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3_0_1]
  simp [f2436_done_r3_0_1_1_3_0_1_0, f2436_done_r3_0_1_1_3_0_1_1, f2436_done_r3_0_1_1_3_0_1_2, f2436_done_r3_0_1_1_3_0_1_3, f2436_done_r3_0_1_1_3_0_1_4]
def f2436_state_r3_0_1_1_3_0_2 : CutState := ⟨12,[6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_3_0_2 : frontier 4 1 f2436_state_r3_0_1_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_2 : cutEval 4 f2436_state_r3_0_1_1_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3_0_2]
  rfl
def f2436_state_r3_0_1_1_3_0 : CutState := ⟨13,[6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_3_0 : frontier 4 1 f2436_state_r3_0_1_1_3_0 = [f2436_state_r3_0_1_1_3_0_0, f2436_state_r3_0_1_1_3_0_1, f2436_state_r3_0_1_1_3_0_2] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0 : cutEval 4 f2436_state_r3_0_1_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3_0]
  simp [f2436_done_r3_0_1_1_3_0_0, f2436_done_r3_0_1_1_3_0_1, f2436_done_r3_0_1_1_3_0_2]
def f2436_state_r3_0_1_1_3_1 : CutState := ⟨13,[6148,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036]),(false,[532,1044]),(false,[164,1060]),(false,[196]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_3_1 : frontier 4 2 f2436_state_r3_0_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_1 : cutEval 4 f2436_state_r3_0_1_1_3_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_3_1]
  rfl
def f2436_state_r3_0_1_1_3_2 : CutState := ⟨13,[6160,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[290,2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_3_2 : frontier 4 5 f2436_state_r3_0_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_2 : cutEval 4 f2436_state_r3_0_1_1_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_1_1_3_2]
  rfl
def f2436_state_r3_0_1_1_3_3 : CutState := ⟨13,[6176,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,1060]),(false,[196,2116,4164]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_3_3 : frontier 4 2 f2436_state_r3_0_1_1_3_3 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_3 : cutEval 4 f2436_state_r3_0_1_1_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_3_3]
  rfl
def f2436_state_r3_0_1_1_3_4 : CutState := ⟨13,[8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_1_1_3_4 : frontier 4 1 f2436_state_r3_0_1_1_3_4 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_4 : cutEval 4 f2436_state_r3_0_1_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3_4]
  rfl
def f2436_state_r3_0_1_1_3 : CutState := ⟨14,[8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_1_1_3 : frontier 4 1 f2436_state_r3_0_1_1_3 = [f2436_state_r3_0_1_1_3_0, f2436_state_r3_0_1_1_3_1, f2436_state_r3_0_1_1_3_2, f2436_state_r3_0_1_1_3_3, f2436_state_r3_0_1_1_3_4] := by decide +kernel
theorem f2436_done_r3_0_1_1_3 : cutEval 4 f2436_state_r3_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3]
  simp [f2436_done_r3_0_1_1_3_0, f2436_done_r3_0_1_1_3_1, f2436_done_r3_0_1_1_3_2, f2436_done_r3_0_1_1_3_3, f2436_done_r3_0_1_1_3_4]
end ShanDenseSearch
