import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block12
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_1_1_3_0_1 : CutState := ⟨12,[6176,9217,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,1060]),(false,[196]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_3_0_1 : frontier 4 2 f2436_state_r4_0_1_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_0_1 : cutEval 4 f2436_state_r4_0_1_1_3_0_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_3_0_1]
  rfl
def f2436_state_r4_0_1_1_3_0_2 : CutState := ⟨12,[9217,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_3_0_2 : frontier 4 1 f2436_state_r4_0_1_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_0_2 : cutEval 4 f2436_state_r4_0_1_1_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_0_2]
  rfl
def f2436_state_r4_0_1_1_3_0 : CutState := ⟨13,[9217,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592,1104]),(false,[224,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_3_0 : frontier 4 1 f2436_state_r4_0_1_1_3_0 = [f2436_state_r4_0_1_1_3_0_0, f2436_state_r4_0_1_1_3_0_1, f2436_state_r4_0_1_1_3_0_2] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_0 : cutEval 4 f2436_state_r4_0_1_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_0]
  simp [f2436_done_r4_0_1_1_3_0_0, f2436_done_r4_0_1_1_3_0_1, f2436_done_r4_0_1_1_3_0_2]
def f2436_state_r4_0_1_1_3_1 : CutState := ⟨13,[9218,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,2058]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[1060]),(false,[]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_3_1 : frontier 4 1 f2436_state_r4_0_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_1 : cutEval 4 f2436_state_r4_0_1_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_1]
  rfl
def f2436_state_r4_0_1_1_3_2_0_0 : CutState := ⟨11,[145,6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138,266]),(false,[1042,8210]),(false,[162,290]),(false,[194,322,8258]),(false,[140]),(false,[532]),(false,[164,2084,4132]),(false,[196,4164]),(false,[592,1104]),(false,[224])],0,10⟩
theorem f2436_children_r4_0_1_1_3_2_0_0 : frontier 4 4 f2436_state_r4_0_1_1_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_0 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_3_2_0_0]
  rfl
def f2436_state_r4_0_1_1_3_2_0_1 : CutState := ⟨11,[529,6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r4_0_1_1_3_2_0_1 : frontier 4 1 f2436_state_r4_0_1_1_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_1 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_3_2_0_1]
  rfl
def f2436_state_r4_0_1_1_3_2_0_2 : CutState := ⟨11,[1041,6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266]),(false,[8210]),(false,[290,1058]),(false,[322,8258]),(false,[2060]),(false,[532]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r4_0_1_1_3_2_0_2 : frontier 4 2 f2436_state_r4_0_1_1_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_2 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_3_2_0_2]
  rfl
def f2436_state_r4_0_1_1_3_2_0_3 : CutState := ⟨11,[4113,6146,9224,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,8258]),(false,[140,2060]),(false,[532]),(false,[164,4132]),(false,[196,4164]),(false,[1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r4_0_1_1_3_2_0_3 : frontier 4 4 f2436_state_r4_0_1_1_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_3_2_0_3 : cutEval 4 f2436_state_r4_0_1_1_3_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_3_2_0_3]
  rfl
end ShanDenseSearch
