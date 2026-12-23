import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block08
import F2436Rep9Block09
import F2436Rep9Block10
import F2436Rep9Block11
import F2436Rep9Block12
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_1_0_1_4 : CutState := ⟨13,[9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274,1042,8210]),(false,[162,290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[548,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_1_0_1_4 : frontier 4 1 f2436_state_r9_0_1_0_1_4 = [f2436_state_r9_0_1_0_1_4_0, f2436_state_r9_0_1_0_1_4_1, f2436_state_r9_0_1_0_1_4_2] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4 : cutEval 4 f2436_state_r9_0_1_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_4]
  simp [f2436_done_r9_0_1_0_1_4_0, f2436_done_r9_0_1_0_1_4_1, f2436_done_r9_0_1_0_1_4_2]
def f2436_state_r9_0_1_0_1_5 : CutState := ⟨13,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_0_1_0_1_5 : frontier 4 1 f2436_state_r9_0_1_0_1_5 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_5 : cutEval 4 f2436_state_r9_0_1_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_5]
  rfl
def f2436_state_r9_0_1_0_1 : CutState := ⟨14,[4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r9_0_1_0_1 : frontier 4 1 f2436_state_r9_0_1_0_1 = [f2436_state_r9_0_1_0_1_0, f2436_state_r9_0_1_0_1_1, f2436_state_r9_0_1_0_1_2, f2436_state_r9_0_1_0_1_3, f2436_state_r9_0_1_0_1_4, f2436_state_r9_0_1_0_1_5] := by decide +kernel
theorem f2436_done_r9_0_1_0_1 : cutEval 4 f2436_state_r9_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1]
  simp [f2436_done_r9_0_1_0_1_0, f2436_done_r9_0_1_0_1_1, f2436_done_r9_0_1_0_1_2, f2436_done_r9_0_1_0_1_3, f2436_done_r9_0_1_0_1_4, f2436_done_r9_0_1_0_1_5]
def f2436_state_r9_0_1_0_2 : CutState := ⟨14,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_0_1_0_2 : frontier 4 1 f2436_state_r9_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_2 : cutEval 4 f2436_state_r9_0_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_2]
  rfl
def f2436_state_r9_0_1_0 : CutState := ⟨15,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[4612,4616]),(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r9_0_1_0 : frontier 4 1 f2436_state_r9_0_1_0 = [f2436_state_r9_0_1_0_0, f2436_state_r9_0_1_0_1, f2436_state_r9_0_1_0_2] := by decide +kernel
theorem f2436_done_r9_0_1_0 : cutEval 4 f2436_state_r9_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0]
  simp [f2436_done_r9_0_1_0_0, f2436_done_r9_0_1_0_1, f2436_done_r9_0_1_0_2]
def f2436_state_r9_0_1_1_0_0 : CutState := ⟨13,[9217,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[2082]),(false,[]),(false,[140,1036]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r9_0_1_1_0_0 : frontier 4 3 f2436_state_r9_0_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_0 : cutEval 4 f2436_state_r9_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_1_0_0]
  rfl
def f2436_state_r9_0_1_1_0_1 : CutState := ⟨13,[9218,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[1060]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r9_0_1_1_0_1 : frontier 4 4 f2436_state_r9_0_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_1 : cutEval 4 f2436_state_r9_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_1_1_0_1]
  rfl
def f2436_state_r9_0_1_1_0_2 : CutState := ⟨13,[9224,4616,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r9_0_1_1_0_2 : frontier 4 2 f2436_state_r9_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_1_0_2 : cutEval 4 f2436_state_r9_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_1_0_2]
  rfl
end ShanDenseSearch
