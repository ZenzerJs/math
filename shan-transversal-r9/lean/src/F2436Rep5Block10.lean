import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep5Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r5_0_1_0_0_3_2 : CutState := ⟨12,[9248,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_1_0_0_3_2 : frontier 4 1 f2436_state_r5_0_1_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_3_2 : cutEval 4 f2436_state_r5_0_1_0_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_3_2]
  rfl
def f2436_state_r5_0_1_0_0_3 : CutState := ⟨13,[9248,8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,2144,4192])],1,11⟩
theorem f2436_children_r5_0_1_0_0_3 : frontier 4 1 f2436_state_r5_0_1_0_0_3 = [f2436_state_r5_0_1_0_0_3_0, f2436_state_r5_0_1_0_0_3_1, f2436_state_r5_0_1_0_0_3_2] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_3 : cutEval 4 f2436_state_r5_0_1_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_3]
  simp [f2436_done_r5_0_1_0_0_3_0, f2436_done_r5_0_1_0_0_3_1, f2436_done_r5_0_1_0_0_3_2]
def f2436_state_r5_0_1_0_0_4 : CutState := ⟨13,[8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r5_0_1_0_0_4 : frontier 4 1 f2436_state_r5_0_1_0_0_4 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_0_4 : cutEval 4 f2436_state_r5_0_1_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0_4]
  rfl
def f2436_state_r5_0_1_0_0 : CutState := ⟨14,[8705,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r5_0_1_0_0 : frontier 4 1 f2436_state_r5_0_1_0_0 = [f2436_state_r5_0_1_0_0_0, f2436_state_r5_0_1_0_0_1, f2436_state_r5_0_1_0_0_2, f2436_state_r5_0_1_0_0_3, f2436_state_r5_0_1_0_0_4] := by decide +kernel
theorem f2436_done_r5_0_1_0_0 : cutEval 4 f2436_state_r5_0_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_0]
  simp [f2436_done_r5_0_1_0_0_0, f2436_done_r5_0_1_0_0_1, f2436_done_r5_0_1_0_0_2, f2436_done_r5_0_1_0_0_3, f2436_done_r5_0_1_0_0_4]
def f2436_state_r5_0_1_0_1_0_0 : CutState := ⟨12,[10256,9217,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042]),(false,[290,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,4116]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r5_0_1_0_1_0_0 : frontier 4 5 f2436_state_r5_0_1_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_0_0 : cutEval 4 f2436_state_r5_0_1_0_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_1_0_0]
  rfl
def f2436_state_r5_0_1_0_1_0_1 : CutState := ⟨12,[10272,9217,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[274,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[2068]),(false,[548,4132]),(false,[]),(false,[8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r5_0_1_0_1_0_1 : frontier 4 5 f2436_state_r5_0_1_0_1_0_1 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_0_1 : cutEval 4 f2436_state_r5_0_1_0_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r5_0_1_0_1_0_1]
  rfl
def f2436_state_r5_0_1_0_1_0_2 : CutState := ⟨12,[9217,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_1_0_2 : frontier 4 1 f2436_state_r5_0_1_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_0_2 : cutEval 4 f2436_state_r5_0_1_0_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_1_0_2]
  rfl
def f2436_state_r5_0_1_0_1_0 : CutState := ⟨13,[9217,8712,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r5_0_1_0_1_0 : frontier 4 1 f2436_state_r5_0_1_0_1_0 = [f2436_state_r5_0_1_0_1_0_0, f2436_state_r5_0_1_0_1_0_1, f2436_state_r5_0_1_0_1_0_2] := by decide +kernel
theorem f2436_done_r5_0_1_0_1_0 : cutEval 4 f2436_state_r5_0_1_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r5_0_1_0_1_0]
  simp [f2436_done_r5_0_1_0_1_0_0, f2436_done_r5_0_1_0_1_0_1, f2436_done_r5_0_1_0_1_0_2]
end ShanDenseSearch
