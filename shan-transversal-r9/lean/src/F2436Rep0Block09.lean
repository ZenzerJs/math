import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_1_0_1_2 : CutState := ⟨13,[6152,9224,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_0_1_0_1_2 : frontier 4 2 f2436_state_r0_0_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_1_2 : cutEval 4 f2436_state_r0_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_1_0_1_2]
  rfl
def f2436_state_r0_0_1_0_1_3 : CutState := ⟨13,[9224,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_0_1_3 : frontier 4 1 f2436_state_r0_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_1_3 : cutEval 4 f2436_state_r0_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0_1_3]
  rfl
def f2436_state_r0_0_1_0_1 : CutState := ⟨14,[9224,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_0_1 : frontier 4 1 f2436_state_r0_0_1_0_1 = [f2436_state_r0_0_1_0_1_0, f2436_state_r0_0_1_0_1_1, f2436_state_r0_0_1_0_1_2, f2436_state_r0_0_1_0_1_3] := by decide +kernel
theorem f2436_done_r0_0_1_0_1 : cutEval 4 f2436_state_r0_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0_1]
  simp [f2436_done_r0_0_1_0_1_0, f2436_done_r0_0_1_0_1_1, f2436_done_r0_0_1_0_1_2, f2436_done_r0_0_1_0_1_3]
def f2436_state_r0_0_1_0_2 : CutState := ⟨14,[9232,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10248,10272]),(false,[145,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,2068,4116]),(false,[164,548,1060]),(false,[]),(false,[208,336,592,2128,4176]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_1_0_2 : frontier 4 3 f2436_state_r0_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_2 : cutEval 4 f2436_state_r0_0_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_0_2]
  rfl
def f2436_state_r0_0_1_0_3 : CutState := ⟨14,[9248,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,2082]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044]),(false,[164,548,2084,4132]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,2144,4192])],2,11⟩
theorem f2436_children_r0_0_1_0_3 : frontier 4 3 f2436_state_r0_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_3 : cutEval 4 f2436_state_r0_0_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_1_0_3]
  rfl
def f2436_state_r0_0_1_0_4 : CutState := ⟨14,[8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r0_0_1_0_4 : frontier 4 1 f2436_state_r0_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_4 : cutEval 4 f2436_state_r0_0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0_4]
  rfl
def f2436_state_r0_0_1_0 : CutState := ⟨15,[8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r0_0_1_0 : frontier 4 1 f2436_state_r0_0_1_0 = [f2436_state_r0_0_1_0_0, f2436_state_r0_0_1_0_1, f2436_state_r0_0_1_0_2, f2436_state_r0_0_1_0_3, f2436_state_r0_0_1_0_4] := by decide +kernel
theorem f2436_done_r0_0_1_0 : cutEval 4 f2436_state_r0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0]
  simp [f2436_done_r0_0_1_0_0, f2436_done_r0_0_1_0_1, f2436_done_r0_0_1_0_2, f2436_done_r0_0_1_0_3, f2436_done_r0_0_1_0_4]
def f2436_state_r0_0_1_1_0 : CutState := ⟨14,[9217,8706,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r0_0_1_1_0 : frontier 4 6 f2436_state_r0_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_1_0 : cutEval 4 f2436_state_r0_0_1_1_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_1_1_0]
  rfl
end ShanDenseSearch
