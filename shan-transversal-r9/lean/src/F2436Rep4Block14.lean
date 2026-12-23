import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_1_1_3_2_0_4 : CutState := ⟨11,[8209,6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266]),(false,[1042]),(false,[162,1058]),(false,[194,8258]),(false,[140,2060]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224])],0,10⟩
theorem f2436_children_r4_0_1_1_3_2_0_4 : frontier 4 4 f2436_state_r4_0_1_1_3_2_0_4 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_4 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_3_2_0_4]
  rfl
def f2436_state_r4_0_1_1_3_2_0_5 : CutState := ⟨11,[6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,266]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_3_2_0_5 : frontier 4 3 f2436_state_r4_0_1_1_3_2_0_5 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_5 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_3_2_0_5]
  rfl
def f2436_state_r4_0_1_1_3_2_0 : CutState := ⟨12,[6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_3_2_0 : frontier 4 1 f2436_state_r4_0_1_1_3_2_0 = [f2436_state_r4_0_1_1_3_2_0_0, f2436_state_r4_0_1_1_3_2_0_1, f2436_state_r4_0_1_1_3_2_0_2, f2436_state_r4_0_1_1_3_2_0_3, f2436_state_r4_0_1_1_3_2_0_4, f2436_state_r4_0_1_1_3_2_0_5] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0 : cutEval 4 f2436_state_r4_0_1_1_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_2_0]
  simp [f2436_done_r4_0_1_1_3_2_0_0, f2436_done_r4_0_1_1_3_2_0_1, f2436_done_r4_0_1_1_3_2_0_2, f2436_done_r4_0_1_1_3_2_0_3, f2436_done_r4_0_1_1_3_2_0_4, f2436_done_r4_0_1_1_3_2_0_5]
def f2436_state_r4_0_1_1_3_2_1 : CutState := ⟨12,[6148,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140]),(false,[532,1044]),(false,[164,1060]),(false,[196]),(false,[592,1104]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_3_2_1 : frontier 4 3 f2436_state_r4_0_1_1_3_2_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_1 : cutEval 4 f2436_state_r4_0_1_1_3_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_3_2_1]
  rfl
def f2436_state_r4_0_1_1_3_2_2 : CutState := ⟨12,[9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_3_2_2 : frontier 4 1 f2436_state_r4_0_1_1_3_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_2 : cutEval 4 f2436_state_r4_0_1_1_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_2_2]
  rfl
def f2436_state_r4_0_1_1_3_2 : CutState := ⟨13,[9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_3_2 : frontier 4 1 f2436_state_r4_0_1_1_3_2 = [f2436_state_r4_0_1_1_3_2_0, f2436_state_r4_0_1_1_3_2_1, f2436_state_r4_0_1_1_3_2_2] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2 : cutEval 4 f2436_state_r4_0_1_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_2]
  simp [f2436_done_r4_0_1_1_3_2_0, f2436_done_r4_0_1_1_3_2_1, f2436_done_r4_0_1_1_3_2_2]
def f2436_state_r4_0_1_1_3_3 : CutState := ⟨13,[9232,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[290,1058]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[2116,4164]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r4_0_1_1_3_3 : frontier 4 2 f2436_state_r4_0_1_1_3_3 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_3 : cutEval 4 f2436_state_r4_0_1_1_3_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_3_3]
  rfl
def f2436_state_r4_0_1_1_3_4 : CutState := ⟨13,[8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_0_1_1_3_4 : frontier 4 1 f2436_state_r4_0_1_1_3_4 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_4 : cutEval 4 f2436_state_r4_0_1_1_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_4]
  rfl
end ShanDenseSearch
