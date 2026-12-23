import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_2_2_2_1_3 : CutState := ⟨11,[10272,9220,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[1058]),(false,[322,8258]),(false,[140,268,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_2_2_2_1_3 : frontier 4 2 f2436_state_r8_0_0_2_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_2_1_3 : cutEval 4 f2436_state_r8_0_0_2_2_2_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_0_2_2_2_1_3]
  rfl
def f2436_state_r8_0_0_2_2_2_1 : CutState := ⟨12,[10272,9220,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[1058]),(false,[322,8258]),(false,[140,268,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_2_2_2_1 : frontier 4 1 f2436_state_r8_0_0_2_2_2_1 = [f2436_state_r8_0_0_2_2_2_1_0, f2436_state_r8_0_0_2_2_2_1_1, f2436_state_r8_0_0_2_2_2_1_2, f2436_state_r8_0_0_2_2_2_1_3] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_2_1 : cutEval 4 f2436_state_r8_0_0_2_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_2_2_1]
  simp [f2436_done_r8_0_0_2_2_2_1_0, f2436_done_r8_0_0_2_2_2_1_1, f2436_done_r8_0_0_2_2_2_1_2, f2436_done_r8_0_0_2_2_2_1_3]
def f2436_state_r8_0_0_2_2_2_2 : CutState := ⟨12,[9220,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[1058,8226]),(false,[322,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_2_2_2_2 : frontier 4 1 f2436_state_r8_0_0_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_2_2 : cutEval 4 f2436_state_r8_0_0_2_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_2_2_2]
  rfl
def f2436_state_r8_0_0_2_2_2 : CutState := ⟨13,[9220,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[1058,8226]),(false,[322,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[1104,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_2_2_2 : frontier 4 1 f2436_state_r8_0_0_2_2_2 = [f2436_state_r8_0_0_2_2_2_0, f2436_state_r8_0_0_2_2_2_1, f2436_state_r8_0_0_2_2_2_2] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_2 : cutEval 4 f2436_state_r8_0_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_2_2]
  simp [f2436_done_r8_0_0_2_2_2_0, f2436_done_r8_0_0_2_2_2_1, f2436_done_r8_0_0_2_2_2_2]
def f2436_state_r8_0_0_2_2_3_0 : CutState := ⟨12,[10244,9224,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[274]),(false,[8226]),(false,[322,8258]),(false,[140,268]),(false,[4116]),(false,[548]),(false,[4164]),(false,[208,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_2_2_3_0 : frontier 4 4 f2436_state_r8_0_0_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_3_0 : cutEval 4 f2436_state_r8_0_0_2_2_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_2_2_3_0]
  rfl
def f2436_state_r8_0_0_2_2_3_1 : CutState := ⟨12,[10272,9224,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[274]),(false,[1058]),(false,[194,322,4162,8258]),(false,[140,268,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_2_2_3_1 : frontier 4 3 f2436_state_r8_0_0_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_3_1 : cutEval 4 f2436_state_r8_0_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_2_2_3_1]
  rfl
def f2436_state_r8_0_0_2_2_3_2 : CutState := ⟨12,[9224,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_2_2_3_2 : frontier 4 1 f2436_state_r8_0_0_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_3_2 : cutEval 4 f2436_state_r8_0_0_2_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_2_3_2]
  rfl
def f2436_state_r8_0_0_2_2_3 : CutState := ⟨13,[9224,8720,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042,4114]),(false,[1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,2060]),(false,[2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_2_2_3 : frontier 4 1 f2436_state_r8_0_0_2_2_3 = [f2436_state_r8_0_0_2_2_3_0, f2436_state_r8_0_0_2_2_3_1, f2436_state_r8_0_0_2_2_3_2] := by decide +kernel
theorem f2436_done_r8_0_0_2_2_3 : cutEval 4 f2436_state_r8_0_0_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_2_3]
  simp [f2436_done_r8_0_0_2_2_3_0, f2436_done_r8_0_0_2_2_3_1, f2436_done_r8_0_0_2_2_3_2]
end ShanDenseSearch
