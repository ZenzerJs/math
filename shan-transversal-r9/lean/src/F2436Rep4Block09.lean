import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_1_1_1_1_1_4 : CutState := ⟨11,[8209,6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[162,2082]),(false,[194,2114]),(false,[140]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592]),(false,[224,608])],0,10⟩
theorem f2436_children_r4_0_1_1_1_1_1_4 : frontier 4 3 f2436_state_r4_0_1_1_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_4 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_1_1_1_4]
  rfl
def f2436_state_r4_0_1_1_1_1_1_5 : CutState := ⟨11,[6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_1_1_1_5 : frontier 4 1 f2436_state_r4_0_1_1_1_1_1_5 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_5 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_1_1_5]
  rfl
def f2436_state_r4_0_1_1_1_1_1 : CutState := ⟨12,[6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_1_1_1 : frontier 4 1 f2436_state_r4_0_1_1_1_1_1 = [f2436_state_r4_0_1_1_1_1_1_0, f2436_state_r4_0_1_1_1_1_1_1, f2436_state_r4_0_1_1_1_1_1_2, f2436_state_r4_0_1_1_1_1_1_3, f2436_state_r4_0_1_1_1_1_1_4, f2436_state_r4_0_1_1_1_1_1_5] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1 : cutEval 4 f2436_state_r4_0_1_1_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_1_1]
  simp [f2436_done_r4_0_1_1_1_1_1_0, f2436_done_r4_0_1_1_1_1_1_1, f2436_done_r4_0_1_1_1_1_1_2, f2436_done_r4_0_1_1_1_1_1_3, f2436_done_r4_0_1_1_1_1_1_4, f2436_done_r4_0_1_1_1_1_1_5]
def f2436_state_r4_0_1_1_1_1_2 : CutState := ⟨12,[9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_1_1_2 : frontier 4 1 f2436_state_r4_0_1_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_2 : cutEval 4 f2436_state_r4_0_1_1_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_1_2]
  rfl
def f2436_state_r4_0_1_1_1_1 : CutState := ⟨13,[9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_1_1 : frontier 4 1 f2436_state_r4_0_1_1_1_1 = [f2436_state_r4_0_1_1_1_1_0, f2436_state_r4_0_1_1_1_1_1, f2436_state_r4_0_1_1_1_1_2] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1 : cutEval 4 f2436_state_r4_0_1_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_1]
  simp [f2436_done_r4_0_1_1_1_1_0, f2436_done_r4_0_1_1_1_1_1, f2436_done_r4_0_1_1_1_1_2]
def f2436_state_r4_0_1_1_1_2 : CutState := ⟨13,[9232,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,2066]),(false,[290,1058]),(false,[322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[548,1060]),(false,[]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_1_2 : frontier 4 2 f2436_state_r4_0_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_2 : cutEval 4 f2436_state_r4_0_1_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_1_2]
  rfl
def f2436_state_r4_0_1_1_1_3 : CutState := ⟨13,[9248,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[274,1042]),(false,[162,290,2082]),(false,[322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548]),(false,[]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_1_3 : frontier 4 2 f2436_state_r4_0_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_3 : cutEval 4 f2436_state_r4_0_1_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_1_3]
  rfl
def f2436_state_r4_0_1_1_1_4 : CutState := ⟨13,[8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_0_1_1_1_4 : frontier 4 1 f2436_state_r4_0_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_4 : cutEval 4 f2436_state_r4_0_1_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_4]
  rfl
end ShanDenseSearch
