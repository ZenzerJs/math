import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_4_2_2_0 : CutState := ⟨13,[9217,8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r7_0_4_2_2_0 : frontier 4 5 f2436_state_r7_0_4_2_2_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_2_0 : cutEval 4 f2436_state_r7_0_4_2_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_4_2_2_0]
  rfl
def f2436_state_r7_0_4_2_2_1 : CutState := ⟨13,[9218,8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[164,1060]),(false,[324]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r7_0_4_2_2_1 : frontier 4 1 f2436_state_r7_0_4_2_2_1 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_2_1 : cutEval 4 f2436_state_r7_0_4_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_2_1]
  rfl
def f2436_state_r7_0_4_2_2_2 : CutState := ⟨13,[9224,8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_2_2_2 : frontier 4 6 f2436_state_r7_0_4_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_2_2 : cutEval 4 f2436_state_r7_0_4_2_2_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_4_2_2_2]
  rfl
def f2436_state_r7_0_4_2_2_3 : CutState := ⟨13,[9232,8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[164,1060]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_4_2_2_3 : frontier 4 2 f2436_state_r7_0_4_2_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_2_3 : cutEval 4 f2436_state_r7_0_4_2_2_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r7_0_4_2_2_3]
  rfl
def f2436_state_r7_0_4_2_2_4 : CutState := ⟨13,[8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_2_2_4 : frontier 4 1 f2436_state_r7_0_4_2_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_2_4 : cutEval 4 f2436_state_r7_0_4_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_2_4]
  rfl
def f2436_state_r7_0_4_2_2 : CutState := ⟨14,[8708,2568,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6146,6148,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[8258]),(false,[140,268,1036,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r7_0_4_2_2 : frontier 4 1 f2436_state_r7_0_4_2_2 = [f2436_state_r7_0_4_2_2_0, f2436_state_r7_0_4_2_2_1, f2436_state_r7_0_4_2_2_2, f2436_state_r7_0_4_2_2_3, f2436_state_r7_0_4_2_2_4] := by decide +kernel
theorem f2436_done_r7_0_4_2_2 : cutEval 4 f2436_state_r7_0_4_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_4_2_2]
  simp [f2436_done_r7_0_4_2_2_0, f2436_done_r7_0_4_2_2_1, f2436_done_r7_0_4_2_2_2, f2436_done_r7_0_4_2_2_3, f2436_done_r7_0_4_2_2_4]
def f2436_state_r7_0_4_2_3_0_0 : CutState := ⟨12,[6160,9217,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[546]),(false,[194,322,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044]),(false,[548]),(false,[196,324,8260]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r7_0_4_2_3_0_0 : frontier 4 4 f2436_state_r7_0_4_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_0_0 : cutEval 4 f2436_state_r7_0_4_2_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_2_3_0_0]
  rfl
def f2436_state_r7_0_4_2_3_0_1_0 : CutState := ⟨11,[145,6176,9217,8720,2568,8480,2305,7,56,73,896,3200,12416,5376],[(false,[545]),(false,[138,266,1034,4106,8202]),(false,[274,2066]),(false,[546,1058]),(false,[194,322]),(false,[140,268,1036,4108,8204]),(false,[276,2068]),(false,[548,1060]),(false,[196,324]),(false,[2128]),(false,[608])],0,10⟩
theorem f2436_children_r7_0_4_2_3_0_1_0 : frontier 4 4 f2436_state_r7_0_4_2_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r7_0_4_2_3_0_1_0 : cutEval 4 f2436_state_r7_0_4_2_3_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_4_2_3_0_1_0]
  rfl
end ShanDenseSearch
