import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_1_1_2_0_1_2 : CutState := ⟨11,[4113,10272,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,8202]),(false,[274]),(false,[1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[1120])],0,10⟩
theorem f2436_children_r3_0_1_1_2_0_1_2 : frontier 4 3 f2436_state_r3_0_1_1_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_1_2 : cutEval 4 f2436_state_r3_0_1_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_1_1_2_0_1_2]
  rfl
def f2436_state_r3_0_1_1_2_0_1_3 : CutState := ⟨11,[10272,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r3_0_1_1_2_0_1_3 : frontier 4 3 f2436_state_r3_0_1_1_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_1_3 : cutEval 4 f2436_state_r3_0_1_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_1_1_2_0_1_3]
  rfl
def f2436_state_r3_0_1_1_2_0_1 : CutState := ⟨12,[10272,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[1058]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r3_0_1_1_2_0_1 : frontier 4 1 f2436_state_r3_0_1_1_2_0_1 = [f2436_state_r3_0_1_1_2_0_1_0, f2436_state_r3_0_1_1_2_0_1_1, f2436_state_r3_0_1_1_2_0_1_2, f2436_state_r3_0_1_1_2_0_1_3] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_1 : cutEval 4 f2436_state_r3_0_1_1_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2_0_1]
  simp [f2436_done_r3_0_1_1_2_0_1_0, f2436_done_r3_0_1_1_2_0_1_1, f2436_done_r3_0_1_1_2_0_1_2, f2436_done_r3_0_1_1_2_0_1_3]
def f2436_state_r3_0_1_1_2_0_2 : CutState := ⟨12,[6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_2_0_2 : frontier 4 1 f2436_state_r3_0_1_1_2_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_2 : cutEval 4 f2436_state_r3_0_1_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2_0_2]
  rfl
def f2436_state_r3_0_1_1_2_0 : CutState := ⟨13,[6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_2_0 : frontier 4 1 f2436_state_r3_0_1_1_2_0 = [f2436_state_r3_0_1_1_2_0_0, f2436_state_r3_0_1_1_2_0_1, f2436_state_r3_0_1_1_2_0_2] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0 : cutEval 4 f2436_state_r3_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2_0]
  simp [f2436_done_r3_0_1_1_2_0_0, f2436_done_r3_0_1_1_2_0_1, f2436_done_r3_0_1_1_2_0_2]
def f2436_state_r3_0_1_1_2_1 : CutState := ⟨13,[6148,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,2066]),(false,[]),(false,[194,322,2114]),(false,[140,1036]),(false,[148,1044]),(false,[548,1060]),(false,[196]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_2_1 : frontier 4 2 f2436_state_r3_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_1 : cutEval 4 f2436_state_r3_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_2_1]
  rfl
def f2436_state_r3_0_1_1_2_2 : CutState := ⟨13,[6160,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042]),(false,[]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044]),(false,[548]),(false,[196,2116,4164]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r3_0_1_1_2_2 : frontier 4 2 f2436_state_r3_0_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_2 : cutEval 4 f2436_state_r3_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_2_2]
  rfl
def f2436_state_r3_0_1_1_2_3 : CutState := ⟨13,[6176,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,266,1034,2058,8202]),(false,[274,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_2_3 : frontier 4 5 f2436_state_r3_0_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_3 : cutEval 4 f2436_state_r3_0_1_1_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_1_1_2_3]
  rfl
end ShanDenseSearch
