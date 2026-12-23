import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block10
import F2436Rep5Block11
import F2436Rep5Block12
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_1_0_3 : CutState := ⟨14,[8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r5_0_1_0_3 : frontier 4 1 f2436_state_r5_0_1_0_3 = [f2436_state_r5_0_1_0_3_0, f2436_state_r5_0_1_0_3_1, f2436_state_r5_0_1_0_3_2, f2436_state_r5_0_1_0_3_3, f2436_state_r5_0_1_0_3_4] := by decide +kernel
theorem f2436_done_r5_0_1_0_3 : cutEval 4 f2436_state_r5_0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_3]
  simp [f2436_done_r5_0_1_0_3_0, f2436_done_r5_0_1_0_3_1, f2436_done_r5_0_1_0_3_2, f2436_done_r5_0_1_0_3_3, f2436_done_r5_0_1_0_3_4]
def f2436_state_r5_0_1_0_4 : CutState := ⟨14,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r5_0_1_0_4 : frontier 4 1 f2436_state_r5_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_4 : cutEval 4 f2436_state_r5_0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_4]
  rfl
def f2436_state_r5_0_1_0 : CutState := ⟨15,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r5_0_1_0 : frontier 4 1 f2436_state_r5_0_1_0 = [f2436_state_r5_0_1_0_0, f2436_state_r5_0_1_0_1, f2436_state_r5_0_1_0_2, f2436_state_r5_0_1_0_3, f2436_state_r5_0_1_0_4] := by decide +kernel
theorem f2436_done_r5_0_1_0 : cutEval 4 f2436_state_r5_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0]
  simp [f2436_done_r5_0_1_0_0, f2436_done_r5_0_1_0_1, f2436_done_r5_0_1_0_2, f2436_done_r5_0_1_0_3, f2436_done_r5_0_1_0_4]
def f2436_state_r5_0_1_1_0 : CutState := ⟨14,[8705,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[2082]),(false,[]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r5_0_1_1_0 : frontier 4 1 f2436_state_r5_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_1_0 : cutEval 4 f2436_state_r5_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_1_0]
  rfl
def f2436_state_r5_0_1_1_1 : CutState := ⟨14,[8706,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[1044]),(false,[1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r5_0_1_1_1 : frontier 4 3 f2436_state_r5_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_1_1 : cutEval 4 f2436_state_r5_0_1_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_1_1_1]
  rfl
def f2436_state_r5_0_1_1_2 : CutState := ⟨14,[8712,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,4106]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r5_0_1_1_2 : frontier 4 3 f2436_state_r5_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_1_2 : cutEval 4 f2436_state_r5_0_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_1_1_2]
  rfl
def f2436_state_r5_0_1_1_3 : CutState := ⟨14,[8720,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9248]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[1060]),(false,[196,4164]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r5_0_1_1_3 : frontier 4 3 f2436_state_r5_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r5_0_1_1_3 : cutEval 4 f2436_state_r5_0_1_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_1_1_3]
  rfl
def f2436_state_r5_0_1_1_4 : CutState := ⟨14,[8736,2564,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10242,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[1044]),(false,[164,1060,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r5_0_1_1_4 : frontier 4 3 f2436_state_r5_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r5_0_1_1_4 : cutEval 4 f2436_state_r5_0_1_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r5_0_1_1_4]
  rfl
end ShanDenseSearch
