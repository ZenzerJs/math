import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_1_1_2_1 : CutState := ⟨13,[9218,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[1044]),(false,[548,1060]),(false,[]),(false,[1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_2_1 : frontier 4 1 f2436_state_r4_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_1 : cutEval 4 f2436_state_r4_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_2_1]
  rfl
def f2436_state_r4_0_1_1_2_2_0_0 : CutState := ⟨11,[145,6146,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,266]),(false,[274,1042]),(false,[8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r4_0_1_1_2_2_0_0 : frontier 4 1 f2436_state_r4_0_1_1_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_0_0 : cutEval 4 f2436_state_r4_0_1_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_2_2_0_0]
  rfl
def f2436_state_r4_0_1_1_2_2_0_1 : CutState := ⟨11,[1041,6146,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266]),(false,[146,274]),(false,[1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208]),(false,[])],0,10⟩
theorem f2436_children_r4_0_1_1_2_2_0_1 : frontier 4 4 f2436_state_r4_0_1_1_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_0_1 : cutEval 4 f2436_state_r4_0_1_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_2_2_0_1]
  rfl
def f2436_state_r4_0_1_1_2_2_0_2 : CutState := ⟨11,[4113,6146,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[148,2068]),(false,[548]),(false,[196,4164]),(false,[208,1104]),(false,[1120])],0,10⟩
theorem f2436_children_r4_0_1_1_2_2_0_2 : frontier 4 4 f2436_state_r4_0_1_1_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_0_2 : cutEval 4 f2436_state_r4_0_1_1_2_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_2_2_0_2]
  rfl
def f2436_state_r4_0_1_1_2_2_0_3 : CutState := ⟨11,[6146,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_2_2_0_3 : frontier 4 4 f2436_state_r4_0_1_1_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_0_3 : cutEval 4 f2436_state_r4_0_1_1_2_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_1_1_2_2_0_3]
  rfl
def f2436_state_r4_0_1_1_2_2_0 : CutState := ⟨12,[6146,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_2_2_0 : frontier 4 1 f2436_state_r4_0_1_1_2_2_0 = [f2436_state_r4_0_1_1_2_2_0_0, f2436_state_r4_0_1_1_2_2_0_1, f2436_state_r4_0_1_1_2_2_0_2, f2436_state_r4_0_1_1_2_2_0_3] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_0 : cutEval 4 f2436_state_r4_0_1_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_2_2_0]
  simp [f2436_done_r4_0_1_1_2_2_0_0, f2436_done_r4_0_1_1_2_2_0_1, f2436_done_r4_0_1_1_2_2_0_2, f2436_done_r4_0_1_1_2_2_0_3]
def f2436_state_r4_0_1_1_2_2_1 : CutState := ⟨12,[6148,9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140]),(false,[148,1044]),(false,[548,1060]),(false,[196]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_1_1_2_2_1 : frontier 4 3 f2436_state_r4_0_1_1_2_2_1 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_1 : cutEval 4 f2436_state_r4_0_1_1_2_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r4_0_1_1_2_2_1]
  rfl
def f2436_state_r4_0_1_1_2_2_2 : CutState := ⟨12,[9224,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_1_1_2_2_2 : frontier 4 1 f2436_state_r4_0_1_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r4_0_1_1_2_2_2 : cutEval 4 f2436_state_r4_0_1_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_1_1_2_2_2]
  rfl
end ShanDenseSearch
