import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block13
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_1_1_0_3 : CutState := ⟨13,[9232,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[148,4116]),(false,[1060]),(false,[4164]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_0_1_1_0_3 : frontier 4 2 f2436_state_r9_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_3 : cutEval 4 f2436_state_r9_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_1_0_3]
  rfl
def f2436_state_r9_0_1_1_0_4 : CutState := ⟨13,[9248,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[164,4132]),(false,[4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_1_1_0_4 : frontier 4 2 f2436_state_r9_0_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_4 : cutEval 4 f2436_state_r9_0_1_1_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_1_0_4]
  rfl
def f2436_state_r9_0_1_1_0_5 : CutState := ⟨13,[4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_0_1_1_0_5 : frontier 4 1 f2436_state_r9_0_1_1_0_5 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_5 : cutEval 4 f2436_state_r9_0_1_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_1_0_5]
  rfl
def f2436_state_r9_0_1_1_0 : CutState := ⟨14,[4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_0_1_1_0 : frontier 4 1 f2436_state_r9_0_1_1_0 = [f2436_state_r9_0_1_1_0_0, f2436_state_r9_0_1_1_0_1, f2436_state_r9_0_1_1_0_2, f2436_state_r9_0_1_1_0_3, f2436_state_r9_0_1_1_0_4, f2436_state_r9_0_1_1_0_5] := by decide +kernel
theorem f2436_done_r9_0_1_1_0 : cutEval 4 f2436_state_r9_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_1_0]
  simp [f2436_done_r9_0_1_1_0_0, f2436_done_r9_0_1_1_0_1, f2436_done_r9_0_1_1_0_2, f2436_done_r9_0_1_1_0_3, f2436_done_r9_0_1_1_0_4, f2436_done_r9_0_1_1_0_5]
def f2436_state_r9_0_1_1_1 : CutState := ⟨14,[2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_0_1_1_1 : frontier 4 1 f2436_state_r9_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_1 : cutEval 4 f2436_state_r9_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_1_1]
  rfl
def f2436_state_r9_0_1_1 : CutState := ⟨15,[2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_0_1_1 : frontier 4 1 f2436_state_r9_0_1_1 = [f2436_state_r9_0_1_1_0, f2436_state_r9_0_1_1_1] := by decide +kernel
theorem f2436_done_r9_0_1_1 : cutEval 4 f2436_state_r9_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_1]
  simp [f2436_done_r9_0_1_1_0, f2436_done_r9_0_1_1_1]
def f2436_state_r9_0_1_2 : CutState := ⟨15,[2568,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612]),(true,[9217,9218,9224,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,4108]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r9_0_1_2 : frontier 4 6 f2436_state_r9_0_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_2 : cutEval 4 f2436_state_r9_0_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_0_1_2]
  rfl
def f2436_state_r9_0_1_3_0 : CutState := ⟨14,[4612,2576,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[]),(false,[]),(false,[140,1036,2060]),(false,[148,1044]),(false,[2084]),(false,[196,2116]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r9_0_1_3_0 : frontier 4 1 f2436_state_r9_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_3_0 : cutEval 4 f2436_state_r9_0_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_3_0]
  rfl
end ShanDenseSearch
