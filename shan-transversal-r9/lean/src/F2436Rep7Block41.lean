import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block40
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_0_2 : CutState := ⟨14,[8712,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r7_0_4_0_2 : frontier 4 1 f2436_state_r7_0_4_0_2 = [f2436_state_r7_0_4_0_2_0, f2436_state_r7_0_4_0_2_1, f2436_state_r7_0_4_0_2_2, f2436_state_r7_0_4_0_2_3, f2436_state_r7_0_4_0_2_4] := by decide +kernel
theorem f2436_done_r7_0_4_0_2 : cutEval 4 f2436_state_r7_0_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_2]
  simp [f2436_done_r7_0_4_0_2_0, f2436_done_r7_0_4_0_2_1, f2436_done_r7_0_4_0_2_2, f2436_done_r7_0_4_0_2_3, f2436_done_r7_0_4_0_2_4]
def f2436_state_r7_0_4_0_3_0_0 : CutState := ⟨12,[6152,9217,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[146,274,1042]),(false,[1058]),(false,[194,322,8258]),(false,[140,268,524,1036,8204]),(false,[2068]),(false,[548]),(false,[]),(false,[336,2128]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_0_3_0_0 : frontier 4 5 f2436_state_r7_0_4_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_0_0 : cutEval 4 f2436_state_r7_0_4_0_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_4_0_3_0_0]
  rfl
def f2436_state_r7_0_4_0_3_0_1 : CutState := ⟨12,[6160,9217,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_0_3_0_1 : frontier 4 1 f2436_state_r7_0_4_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_0_1 : cutEval 4 f2436_state_r7_0_4_0_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_0_1]
  rfl
def f2436_state_r7_0_4_0_3_0_2 : CutState := ⟨12,[6176,9217,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,1034,4106,8202]),(false,[146,274]),(false,[1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548]),(false,[]),(false,[208,336,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r7_0_4_0_3_0_2 : frontier 4 5 f2436_state_r7_0_4_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_0_2 : cutEval 4 f2436_state_r7_0_4_0_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_4_0_3_0_2]
  rfl
def f2436_state_r7_0_4_0_3_0_3 : CutState := ⟨12,[9217,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_0_3 : frontier 4 1 f2436_state_r7_0_4_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_0_3 : cutEval 4 f2436_state_r7_0_4_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_0_3]
  rfl
def f2436_state_r7_0_4_0_3_0 : CutState := ⟨13,[9217,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_0 : frontier 4 1 f2436_state_r7_0_4_0_3_0 = [f2436_state_r7_0_4_0_3_0_0, f2436_state_r7_0_4_0_3_0_1, f2436_state_r7_0_4_0_3_0_2, f2436_state_r7_0_4_0_3_0_3] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_0 : cutEval 4 f2436_state_r7_0_4_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_0]
  simp [f2436_done_r7_0_4_0_3_0_0, f2436_done_r7_0_4_0_3_0_1, f2436_done_r7_0_4_0_3_0_2, f2436_done_r7_0_4_0_3_0_3]
def f2436_state_r7_0_4_0_3_1 : CutState := ⟨13,[9218,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[146,274]),(false,[]),(false,[194,322,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r7_0_4_0_3_1 : frontier 4 1 f2436_state_r7_0_4_0_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_1 : cutEval 4 f2436_state_r7_0_4_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_1]
  rfl
def f2436_state_r7_0_4_0_3_2_0 : CutState := ⟨12,[6148,9220,8720,2562,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[274]),(false,[]),(false,[322]),(false,[140,268,524]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r7_0_4_0_3_2_0 : frontier 4 1 f2436_state_r7_0_4_0_3_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_0_3_2_0 : cutEval 4 f2436_state_r7_0_4_0_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_0_3_2_0]
  rfl
end ShanDenseSearch
