import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block08
import F2436Rep7Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_1_0_3_0 : CutState := ⟨13,[9217,8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,529,4113]),(false,[161,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r7_0_1_0_3_0 : frontier 4 6 f2436_state_r7_0_1_0_3_0 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_3_0 : cutEval 4 f2436_state_r7_0_1_0_3_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r7_0_1_0_3_0]
  rfl
def f2436_state_r7_0_1_0_3_1 : CutState := ⟨13,[9218,8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[162,290]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r7_0_1_0_3_1 : frontier 4 1 f2436_state_r7_0_1_0_3_1 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_3_1 : cutEval 4 f2436_state_r7_0_1_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0_3_1]
  rfl
def f2436_state_r7_0_1_0_3_2 : CutState := ⟨13,[9224,8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r7_0_1_0_3_2 : frontier 4 5 f2436_state_r7_0_1_0_3_2 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_3_2 : cutEval 4 f2436_state_r7_0_1_0_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_1_0_3_2]
  rfl
def f2436_state_r7_0_1_0_3_3 : CutState := ⟨13,[9232,8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r7_0_1_0_3_3 : frontier 4 1 f2436_state_r7_0_1_0_3_3 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_3_3 : cutEval 4 f2436_state_r7_0_1_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0_3_3]
  rfl
def f2436_state_r7_0_1_0_3_4 : CutState := ⟨13,[8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_0_3_4 : frontier 4 1 f2436_state_r7_0_1_0_3_4 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_3_4 : cutEval 4 f2436_state_r7_0_1_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0_3_4]
  rfl
def f2436_state_r7_0_1_0_3 : CutState := ⟨14,[8736,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_0_1_0_3 : frontier 4 1 f2436_state_r7_0_1_0_3 = [f2436_state_r7_0_1_0_3_0, f2436_state_r7_0_1_0_3_1, f2436_state_r7_0_1_0_3_2, f2436_state_r7_0_1_0_3_3, f2436_state_r7_0_1_0_3_4] := by decide +kernel
theorem f2436_done_r7_0_1_0_3 : cutEval 4 f2436_state_r7_0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0_3]
  simp [f2436_done_r7_0_1_0_3_0, f2436_done_r7_0_1_0_3_1, f2436_done_r7_0_1_0_3_2, f2436_done_r7_0_1_0_3_3, f2436_done_r7_0_1_0_3_4]
def f2436_state_r7_0_1_0_4 : CutState := ⟨14,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_0_1_0_4 : frontier 4 1 f2436_state_r7_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r7_0_1_0_4 : cutEval 4 f2436_state_r7_0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0_4]
  rfl
def f2436_state_r7_0_1_0 : CutState := ⟨15,[2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8712,8720,8736]),(true,[9217,9218,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_0_1_0 : frontier 4 1 f2436_state_r7_0_1_0 = [f2436_state_r7_0_1_0_0, f2436_state_r7_0_1_0_1, f2436_state_r7_0_1_0_2, f2436_state_r7_0_1_0_3, f2436_state_r7_0_1_0_4] := by decide +kernel
theorem f2436_done_r7_0_1_0 : cutEval 4 f2436_state_r7_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_1_0]
  simp [f2436_done_r7_0_1_0_0, f2436_done_r7_0_1_0_1, f2436_done_r7_0_1_0_2, f2436_done_r7_0_1_0_3, f2436_done_r7_0_1_0_4]
end ShanDenseSearch
