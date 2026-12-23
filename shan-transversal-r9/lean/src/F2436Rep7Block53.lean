import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block51
import F2436Rep7Block52
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_3_1_3 : CutState := ⟨13,[9232,8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274]),(false,[]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[8260]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_3_1_3 : frontier 4 1 f2436_state_r7_0_4_3_1_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_3 : cutEval 4 f2436_state_r7_0_4_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1_3]
  rfl
def f2436_state_r7_0_4_3_1_4 : CutState := ⟨13,[8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_3_1_4 : frontier 4 1 f2436_state_r7_0_4_3_1_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_1_4 : cutEval 4 f2436_state_r7_0_4_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1_4]
  rfl
def f2436_state_r7_0_4_3_1 : CutState := ⟨14,[8706,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6176]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042]),(false,[2082,4130]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548]),(false,[8260]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_3_1 : frontier 4 1 f2436_state_r7_0_4_3_1 = [f2436_state_r7_0_4_3_1_0, f2436_state_r7_0_4_3_1_1, f2436_state_r7_0_4_3_1_2, f2436_state_r7_0_4_3_1_3, f2436_state_r7_0_4_3_1_4] := by decide +kernel
theorem f2436_done_r7_0_4_3_1 : cutEval 4 f2436_state_r7_0_4_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_1]
  simp [f2436_done_r7_0_4_3_1_0, f2436_done_r7_0_4_3_1_1, f2436_done_r7_0_4_3_1_2, f2436_done_r7_0_4_3_1_3, f2436_done_r7_0_4_3_1_4]
def f2436_state_r7_0_4_3_2_0_0_0 : CutState := ⟨11,[145,6152,9217,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,266,522,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036]),(false,[276,1044]),(false,[2084,4132]),(false,[196,324]),(false,[336]),(false,[608,4192])],0,10⟩
theorem f2436_children_r7_0_4_3_2_0_0_0 : frontier 4 4 f2436_state_r7_0_4_3_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_2_0_0_0 : cutEval 4 f2436_state_r7_0_4_3_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_3_2_0_0_0]
  rfl
def f2436_state_r7_0_4_3_2_0_0_1 : CutState := ⟨11,[4113,6152,9217,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,324]),(false,[336]),(false,[608,2144,4192])],0,10⟩
theorem f2436_children_r7_0_4_3_2_0_0_1 : frontier 4 4 f2436_state_r7_0_4_3_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_2_0_0_1 : cutEval 4 f2436_state_r7_0_4_3_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_3_2_0_0_1]
  rfl
def f2436_state_r7_0_4_3_2_0_0_2 : CutState := ⟨11,[6152,9217,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,522,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,324]),(false,[336]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r7_0_4_3_2_0_0_2 : frontier 4 2 f2436_state_r7_0_4_3_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_2_0_0_2 : cutEval 4 f2436_state_r7_0_4_3_2_0_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_3_2_0_0_2]
  rfl
def f2436_state_r7_0_4_3_2_0_0 : CutState := ⟨12,[6152,9217,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[2084,4132]),(false,[196,324]),(false,[336]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r7_0_4_3_2_0_0 : frontier 4 1 f2436_state_r7_0_4_3_2_0_0 = [f2436_state_r7_0_4_3_2_0_0_0, f2436_state_r7_0_4_3_2_0_0_1, f2436_state_r7_0_4_3_2_0_0_2] := by decide +kernel
theorem f2436_done_r7_0_4_3_2_0_0 : cutEval 4 f2436_state_r7_0_4_3_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_2_0_0]
  simp [f2436_done_r7_0_4_3_2_0_0_0, f2436_done_r7_0_4_3_2_0_0_1, f2436_done_r7_0_4_3_2_0_0_2]
def f2436_state_r7_0_4_3_2_0_1 : CutState := ⟨12,[6176,9217,8708,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,336]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_3_2_0_1 : frontier 4 1 f2436_state_r7_0_4_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_3_2_0_1 : cutEval 4 f2436_state_r7_0_4_3_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_3_2_0_1]
  rfl
end ShanDenseSearch
