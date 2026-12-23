import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_1_1_2_0 : CutState := ⟨13,[6146,9224,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[148,532,2068,4116]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r2_0_1_1_2_0 : frontier 4 5 f2436_state_r2_0_1_1_2_0 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_2_0 : cutEval 4 f2436_state_r2_0_1_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_1_1_2_0]
  rfl
def f2436_state_r2_0_1_1_2_1 : CutState := ⟨13,[6148,9224,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140]),(false,[148,532,1044]),(false,[164,548,1060]),(false,[196]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r2_0_1_1_2_1 : frontier 4 2 f2436_state_r2_0_1_1_2_1 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_2_1 : cutEval 4 f2436_state_r2_0_1_1_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_1_1_2_1]
  rfl
def f2436_state_r2_0_1_1_2_2 : CutState := ⟨13,[9224,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_0_1_1_2_2 : frontier 4 1 f2436_state_r2_0_1_1_2_2 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_2_2 : cutEval 4 f2436_state_r2_0_1_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_1_1_2_2]
  rfl
def f2436_state_r2_0_1_1_2 : CutState := ⟨14,[9224,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_0_1_1_2 : frontier 4 1 f2436_state_r2_0_1_1_2 = [f2436_state_r2_0_1_1_2_0, f2436_state_r2_0_1_1_2_1, f2436_state_r2_0_1_1_2_2] := by decide +kernel
theorem f2436_done_r2_0_1_1_2 : cutEval 4 f2436_state_r2_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_1_1_2]
  simp [f2436_done_r2_0_1_1_2_0, f2436_done_r2_0_1_1_2_1, f2436_done_r2_0_1_1_2_2]
def f2436_state_r2_0_1_1_3 : CutState := ⟨14,[9232,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,2066]),(false,[290,1058,8226]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[148,532,2068,4116]),(false,[548,1060]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r2_0_1_1_3 : frontier 4 2 f2436_state_r2_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_3 : cutEval 4 f2436_state_r2_0_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_1_1_3]
  rfl
def f2436_state_r2_0_1_1_4 : CutState := ⟨14,[9248,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[274,1042,8210]),(false,[162,290,2082]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[532,1044]),(false,[164,548,2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,608,2144,4192])],2,11⟩
theorem f2436_children_r2_0_1_1_4 : frontier 4 2 f2436_state_r2_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_4 : cutEval 4 f2436_state_r2_0_1_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_1_1_4]
  rfl
def f2436_state_r2_0_1_1_5 : CutState := ⟨14,[4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_0_1_1_5 : frontier 4 1 f2436_state_r2_0_1_1_5 = [] := by decide +kernel
theorem f2436_done_r2_0_1_1_5 : cutEval 4 f2436_state_r2_0_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_1_1_5]
  rfl
def f2436_state_r2_0_1_1 : CutState := ⟨15,[4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6146,6148,6160,6176]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r2_0_1_1 : frontier 4 1 f2436_state_r2_0_1_1 = [f2436_state_r2_0_1_1_0, f2436_state_r2_0_1_1_1, f2436_state_r2_0_1_1_2, f2436_state_r2_0_1_1_3, f2436_state_r2_0_1_1_4, f2436_state_r2_0_1_1_5] := by decide +kernel
theorem f2436_done_r2_0_1_1 : cutEval 4 f2436_state_r2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_1_1]
  simp [f2436_done_r2_0_1_1_0, f2436_done_r2_0_1_1_1, f2436_done_r2_0_1_1_2, f2436_done_r2_0_1_1_3, f2436_done_r2_0_1_1_4, f2436_done_r2_0_1_1_5]
end ShanDenseSearch
