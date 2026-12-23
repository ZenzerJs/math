import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block12
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_1_2_2_2 : CutState := ⟨13,[9224,8720,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_1_2_2_2 : frontier 4 3 f2436_state_r7_0_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_2_2 : cutEval 4 f2436_state_r7_0_1_2_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_1_2_2_2]
  rfl
def f2436_state_r7_0_1_2_2_3 : CutState := ⟨13,[9248,8720,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042]),(false,[]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,1044]),(false,[548]),(false,[196,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r7_0_1_2_2_3 : frontier 4 1 f2436_state_r7_0_1_2_2_3 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_2_3 : cutEval 4 f2436_state_r7_0_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_2_3]
  rfl
def f2436_state_r7_0_1_2_2_4 : CutState := ⟨13,[8720,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r7_0_1_2_2_4 : frontier 4 1 f2436_state_r7_0_1_2_2_4 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_2_4 : cutEval 4 f2436_state_r7_0_1_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_2_4]
  rfl
def f2436_state_r7_0_1_2_2 : CutState := ⟨14,[8720,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[6146,6148,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r7_0_1_2_2 : frontier 4 1 f2436_state_r7_0_1_2_2 = [f2436_state_r7_0_1_2_2_0, f2436_state_r7_0_1_2_2_1, f2436_state_r7_0_1_2_2_2, f2436_state_r7_0_1_2_2_3, f2436_state_r7_0_1_2_2_4] := by decide +kernel
theorem f2436_done_r7_0_1_2_2 : cutEval 4 f2436_state_r7_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_2]
  simp [f2436_done_r7_0_1_2_2_0, f2436_done_r7_0_1_2_2_1, f2436_done_r7_0_1_2_2_2, f2436_done_r7_0_1_2_2_3, f2436_done_r7_0_1_2_2_4]
def f2436_state_r7_0_1_2_3_0 : CutState := ⟨13,[9217,8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,1036,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r7_0_1_2_3_0 : frontier 4 5 f2436_state_r7_0_1_2_3_0 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_3_0 : cutEval 4 f2436_state_r7_0_1_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_1_2_3_0]
  rfl
def f2436_state_r7_0_1_2_3_1 : CutState := ⟨13,[9218,8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036,4108]),(false,[532,1044]),(false,[164,1060]),(false,[]),(false,[592]),(false,[2144,4192])],1,11⟩
theorem f2436_children_r7_0_1_2_3_1 : frontier 4 1 f2436_state_r7_0_1_2_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_3_1 : cutEval 4 f2436_state_r7_0_1_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_3_1]
  rfl
def f2436_state_r7_0_1_2_3_2 : CutState := ⟨13,[9224,8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_1_2_3_2 : frontier 4 4 f2436_state_r7_0_1_2_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_3_2 : cutEval 4 f2436_state_r7_0_1_2_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_0_1_2_3_2]
  rfl
def f2436_state_r7_0_1_2_3_3 : CutState := ⟨13,[9232,8736,2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[532]),(false,[164,1060]),(false,[196,2116,4164]),(false,[592]),(false,[])],1,11⟩
theorem f2436_children_r7_0_1_2_3_3 : frontier 4 1 f2436_state_r7_0_1_2_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_1_2_3_3 : cutEval 4 f2436_state_r7_0_1_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_2_3_3]
  rfl
end ShanDenseSearch
