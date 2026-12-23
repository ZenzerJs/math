import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_0_1_0_1_1_1 : CutState := ⟨12,[9218,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274]),(false,[]),(false,[194,322]),(false,[140,1036,2060]),(false,[]),(false,[548]),(false,[]),(false,[1104,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_1_0_1_1_1 : frontier 4 1 f2436_state_r11_0_1_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_1 : cutEval 4 f2436_state_r11_0_1_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_0_1_1_1]
  rfl
def f2436_state_r11_0_1_0_1_1_2_0 : CutState := ⟨11,[145,9224,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129,8225]),(false,[138,266]),(false,[274,1042]),(false,[8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[548]),(false,[2116]),(false,[1104]),(false,[608])],0,10⟩
theorem f2436_children_r11_0_1_0_1_1_2_0 : frontier 4 4 f2436_state_r11_0_1_0_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_2_0 : cutEval 4 f2436_state_r11_0_1_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_0_1_0_1_1_2_0]
  rfl
def f2436_state_r11_0_1_0_1_1_2_1 : CutState := ⟨11,[1041,9224,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129,8225]),(false,[138,266]),(false,[146,274]),(false,[1058,8226]),(false,[322,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208]),(false,[608,1120])],0,10⟩
theorem f2436_children_r11_0_1_0_1_1_2_1 : frontier 4 3 f2436_state_r11_0_1_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_2_1 : cutEval 4 f2436_state_r11_0_1_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_1_0_1_1_2_1]
  rfl
def f2436_state_r11_0_1_0_1_1_2_2 : CutState := ⟨11,[4113,9224,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068]),(false,[548]),(false,[4164]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r11_0_1_0_1_1_2_2 : frontier 4 3 f2436_state_r11_0_1_0_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_2_2 : cutEval 4 f2436_state_r11_0_1_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_1_0_1_1_2_2]
  rfl
def f2436_state_r11_0_1_0_1_1_2_3 : CutState := ⟨11,[9224,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_1_0_1_1_2_3 : frontier 4 3 f2436_state_r11_0_1_0_1_1_2_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_2_3 : cutEval 4 f2436_state_r11_0_1_0_1_1_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_0_1_0_1_1_2_3]
  rfl
def f2436_state_r11_0_1_0_1_1_2 : CutState := ⟨12,[9224,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r11_0_1_0_1_1_2 : frontier 4 1 f2436_state_r11_0_1_0_1_1_2 = [f2436_state_r11_0_1_0_1_1_2_0, f2436_state_r11_0_1_0_1_1_2_1, f2436_state_r11_0_1_0_1_1_2_2, f2436_state_r11_0_1_0_1_1_2_3] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_2 : cutEval 4 f2436_state_r11_0_1_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_0_1_1_2]
  simp [f2436_done_r11_0_1_0_1_1_2_0, f2436_done_r11_0_1_0_1_1_2_1, f2436_done_r11_0_1_0_1_1_2_2, f2436_done_r11_0_1_0_1_1_2_3]
def f2436_state_r11_0_1_0_1_1_3 : CutState := ⟨12,[9248,8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[]),(false,[322,8258]),(false,[140,1036,2060]),(false,[]),(false,[548]),(false,[2116,4164]),(false,[1104]),(false,[608])],0,11⟩
theorem f2436_children_r11_0_1_0_1_1_3 : frontier 4 1 f2436_state_r11_0_1_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_3 : cutEval 4 f2436_state_r11_0_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_0_1_1_3]
  rfl
def f2436_state_r11_0_1_0_1_1_4 : CutState := ⟨12,[8720,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r11_0_1_0_1_1_4 : frontier 4 1 f2436_state_r11_0_1_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r11_0_1_0_1_1_4 : cutEval 4 f2436_state_r11_0_1_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_0_1_0_1_1_4]
  rfl
end ShanDenseSearch
