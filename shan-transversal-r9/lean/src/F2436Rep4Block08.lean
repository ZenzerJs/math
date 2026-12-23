import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_1_1_1_0_1 : CutState := ⟨12,[6176,9217,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,266,1034,2058]),(false,[274,2066]),(false,[162,290,1058]),(false,[194,322]),(false,[140,1036,2060]),(false,[532]),(false,[548,1060]),(false,[]),(false,[208,592,2128,4176]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_1_0_1 : frontier 4 5 f2436_state_r4_0_1_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_0_1 : cutEval 4 f2436_state_r4_0_1_1_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_1_1_1_0_1]
  rfl
def f2436_state_r4_0_1_1_1_0_2 : CutState := ⟨12,[9217,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_1_0_2 : frontier 4 1 f2436_state_r4_0_1_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_0_2 : cutEval 4 f2436_state_r4_0_1_1_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_0_2]
  rfl
def f2436_state_r4_0_1_1_1_0 : CutState := ⟨13,[9217,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_0_1_1_1_0 : frontier 4 1 f2436_state_r4_0_1_1_1_0 = [f2436_state_r4_0_1_1_1_0_0, f2436_state_r4_0_1_1_1_0_1, f2436_state_r4_0_1_1_1_0_2] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_0 : cutEval 4 f2436_state_r4_0_1_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_1_0]
  simp [f2436_done_r4_0_1_1_1_0_0, f2436_done_r4_0_1_1_1_0_1, f2436_done_r4_0_1_1_1_0_2]
def f2436_state_r4_0_1_1_1_1_0 : CutState := ⟨12,[6146,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[194,322]),(false,[140,2060]),(false,[532]),(false,[548]),(false,[]),(false,[208,592,1104]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_1_1_0 : frontier 4 4 f2436_state_r4_0_1_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_0 : cutEval 4 f2436_state_r4_0_1_1_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_1_1_0]
  rfl
def f2436_state_r4_0_1_1_1_1_1_0 : CutState := ⟨11,[145,6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,266,2058]),(false,[274,2066]),(false,[162]),(false,[194]),(false,[140]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[592,1104]),(false,[224])],0,10⟩
theorem f2436_children_r4_0_1_1_1_1_1_0 : frontier 4 3 f2436_state_r4_0_1_1_1_1_1_0 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_0 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_1_1_1_0]
  rfl
def f2436_state_r4_0_1_1_1_1_1_1 : CutState := ⟨11,[529,6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[2082]),(false,[2114]),(false,[140]),(false,[1044]),(false,[548,1060]),(false,[]),(false,[208,1104]),(false,[1120])],0,10⟩
theorem f2436_children_r4_0_1_1_1_1_1_1 : frontier 4 2 f2436_state_r4_0_1_1_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_1 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_1_1_1_1]
  rfl
def f2436_state_r4_0_1_1_1_1_1_2 : CutState := ⟨11,[1041,6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[290]),(false,[322]),(false,[140]),(false,[532]),(false,[548,1060]),(false,[]),(false,[208,592]),(false,[608])],0,10⟩
theorem f2436_children_r4_0_1_1_1_1_1_2 : frontier 4 2 f2436_state_r4_0_1_1_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_2 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_0_1_1_1_1_1_2]
  rfl
def f2436_state_r4_0_1_1_1_1_1_3 : CutState := ⟨11,[4113,6148,9224,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[162,290]),(false,[194,322]),(false,[140]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,1104]),(false,[224,1120])],0,10⟩
theorem f2436_children_r4_0_1_1_1_1_1_3 : frontier 4 3 f2436_state_r4_0_1_1_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_1_1_1_3 : cutEval 4 f2436_state_r4_0_1_1_1_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_1_1_1_3]
  rfl
end ShanDenseSearch
