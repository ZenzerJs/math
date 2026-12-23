import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_0_3_2_1_0 : CutState := ⟨11,[145,6152,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[1058]),(false,[8258]),(false,[140,268,524]),(false,[2068]),(false,[548]),(false,[2116]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r7_0_4_0_3_2_1_0 : frontier 4 2 f2436_state_r7_0_4_0_3_2_1_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_1_0 : cutEval 4 f2436_state_r7_0_4_0_3_2_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_0_3_2_1_0]
  rfl
def f2436_state_r7_0_4_0_3_2_1_1 : CutState := ⟨11,[1041,6152,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[146,274]),(false,[1058]),(false,[322]),(false,[524]),(false,[2068]),(false,[548]),(false,[2116]),(false,[336,2128]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_0_3_2_1_1 : frontier 4 2 f2436_state_r7_0_4_0_3_2_1_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_1_1 : cutEval 4 f2436_state_r7_0_4_0_3_2_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_0_3_2_1_1]
  rfl
def f2436_state_r7_0_4_0_3_2_1_2 : CutState := ⟨11,[4113,6152,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058]),(false,[322,8258]),(false,[268]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[336]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_0_3_2_1_2 : frontier 4 3 f2436_state_r7_0_4_0_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_1_2 : cutEval 4 f2436_state_r7_0_4_0_3_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_4_0_3_2_1_2]
  rfl
def f2436_state_r7_0_4_0_3_2_1_3 : CutState := ⟨11,[6152,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058]),(false,[322,8258]),(false,[140,268,524]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[336,2128]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_0_3_2_1_3 : frontier 4 3 f2436_state_r7_0_4_0_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_1_3 : cutEval 4 f2436_state_r7_0_4_0_3_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_4_0_3_2_1_3]
  rfl
def f2436_state_r7_0_4_0_3_2_1 : CutState := ⟨12,[6152,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058]),(false,[322,8258]),(false,[140,268,524]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[336,2128]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_0_3_2_1 : frontier 4 1 f2436_state_r7_0_4_0_3_2_1 = [f2436_state_r7_0_4_0_3_2_1_0, f2436_state_r7_0_4_0_3_2_1_1, f2436_state_r7_0_4_0_3_2_1_2, f2436_state_r7_0_4_0_3_2_1_3] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_1 : cutEval 4 f2436_state_r7_0_4_0_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_2_1]
  simp [f2436_done_r7_0_4_0_3_2_1_0, f2436_done_r7_0_4_0_3_2_1_1, f2436_done_r7_0_4_0_3_2_1_2, f2436_done_r7_0_4_0_3_2_1_3]
def f2436_state_r7_0_4_0_3_2_2 : CutState := ⟨12,[9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058]),(false,[322,8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_2_2 : frontier 4 1 f2436_state_r7_0_4_0_3_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_2 : cutEval 4 f2436_state_r7_0_4_0_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_2_2]
  rfl
def f2436_state_r7_0_4_0_3_2 : CutState := ⟨13,[9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058]),(false,[322,8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_2 : frontier 4 1 f2436_state_r7_0_4_0_3_2 = [f2436_state_r7_0_4_0_3_2_0, f2436_state_r7_0_4_0_3_2_1, f2436_state_r7_0_4_0_3_2_2] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2 : cutEval 4 f2436_state_r7_0_4_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_2]
  simp [f2436_done_r7_0_4_0_3_2_0, f2436_done_r7_0_4_0_3_2_1, f2436_done_r7_0_4_0_3_2_2]
def f2436_state_r7_0_4_0_3_3 : CutState := ⟨13,[9224,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042]),(false,[1058]),(false,[194,322,4162,8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[208,336,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_3 : frontier 4 4 f2436_state_r7_0_4_0_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_3 : cutEval 4 f2436_state_r7_0_4_0_3_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_0_3_3]
  rfl
end ShanDenseSearch
