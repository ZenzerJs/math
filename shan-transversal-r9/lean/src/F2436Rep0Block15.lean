import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block13
import F2436Rep0Block14
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_1_4_0_3 : CutState := ⟨13,[9217,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_0_1_4_0_3 : frontier 4 1 f2436_state_r0_0_1_4_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_0_3 : cutEval 4 f2436_state_r0_0_1_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_4_0_3]
  rfl
def f2436_state_r0_0_1_4_0 : CutState := ⟨14,[9217,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_0_1_4_0 : frontier 4 1 f2436_state_r0_0_1_4_0 = [f2436_state_r0_0_1_4_0_0, f2436_state_r0_0_1_4_0_1, f2436_state_r0_0_1_4_0_2, f2436_state_r0_0_1_4_0_3] := by decide +kernel
theorem f2436_done_r0_0_1_4_0 : cutEval 4 f2436_state_r0_0_1_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_4_0]
  simp [f2436_done_r0_0_1_4_0_0, f2436_done_r0_0_1_4_0_1, f2436_done_r0_0_1_4_0_2, f2436_done_r0_0_1_4_0_3]
def f2436_state_r0_0_1_4_1 : CutState := ⟨14,[9218,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[164,1060]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r0_0_1_4_1 : frontier 4 1 f2436_state_r0_0_1_4_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_1 : cutEval 4 f2436_state_r0_0_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_4_1]
  rfl
def f2436_state_r0_0_1_4_2_0 : CutState := ⟨13,[6146,9224,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,2060,4108]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_1_4_2_0 : frontier 4 5 f2436_state_r0_0_1_4_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_2_0 : cutEval 4 f2436_state_r0_0_1_4_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_1_4_2_0]
  rfl
def f2436_state_r0_0_1_4_2_1 : CutState := ⟨13,[6148,9224,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,524]),(false,[532,1044]),(false,[164,1060]),(false,[196]),(false,[592,1104,8272]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_1_4_2_1 : frontier 4 2 f2436_state_r0_0_1_4_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_2_1 : cutEval 4 f2436_state_r0_0_1_4_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_1_4_2_1]
  rfl
def f2436_state_r0_0_1_4_2_2 : CutState := ⟨13,[6152,9224,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_0_1_4_2_2 : frontier 4 2 f2436_state_r0_0_1_4_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_2_2 : cutEval 4 f2436_state_r0_0_1_4_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_1_4_2_2]
  rfl
def f2436_state_r0_0_1_4_2_3 : CutState := ⟨13,[9224,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_0_1_4_2_3 : frontier 4 1 f2436_state_r0_0_1_4_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_4_2_3 : cutEval 4 f2436_state_r0_0_1_4_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_4_2_3]
  rfl
def f2436_state_r0_0_1_4_2 : CutState := ⟨14,[9224,8736,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[1042,8210]),(false,[162,290,1058,2082]),(false,[194,322,2114,8258]),(false,[140,524,2060,4108]),(false,[532,1044]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_0_1_4_2 : frontier 4 1 f2436_state_r0_0_1_4_2 = [f2436_state_r0_0_1_4_2_0, f2436_state_r0_0_1_4_2_1, f2436_state_r0_0_1_4_2_2, f2436_state_r0_0_1_4_2_3] := by decide +kernel
theorem f2436_done_r0_0_1_4_2 : cutEval 4 f2436_state_r0_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_4_2]
  simp [f2436_done_r0_0_1_4_2_0, f2436_done_r0_0_1_4_2_1, f2436_done_r0_0_1_4_2_2, f2436_done_r0_0_1_4_2_3]
end ShanDenseSearch
