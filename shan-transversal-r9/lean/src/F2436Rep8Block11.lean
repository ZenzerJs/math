import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block10
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_3_0_1_3 : CutState := ⟨12,[9220,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_0_1_3 : frontier 4 1 f2436_state_r8_0_0_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_1_3 : cutEval 4 f2436_state_r8_0_0_3_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_1_3]
  rfl
def f2436_state_r8_0_0_3_0_1 : CutState := ⟨13,[9220,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_0_1 : frontier 4 1 f2436_state_r8_0_0_3_0_1 = [f2436_state_r8_0_0_3_0_1_0, f2436_state_r8_0_0_3_0_1_1, f2436_state_r8_0_0_3_0_1_2, f2436_state_r8_0_0_3_0_1_3] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_1 : cutEval 4 f2436_state_r8_0_0_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_1]
  simp [f2436_done_r8_0_0_3_0_1_0, f2436_done_r8_0_0_3_0_1_1, f2436_done_r8_0_0_3_0_1_2, f2436_done_r8_0_0_3_0_1_3]
def f2436_state_r8_0_0_3_0_2 : CutState := ⟨13,[9224,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[146,274,1042,8210]),(false,[1058,4130]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_0_2 : frontier 4 5 f2436_state_r8_0_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_2 : cutEval 4 f2436_state_r8_0_0_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_3_0_2]
  rfl
def f2436_state_r8_0_0_3_0_3 : CutState := ⟨13,[9232,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274]),(false,[162,1058]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548]),(false,[]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_0_3 : frontier 4 5 f2436_state_r8_0_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_3 : cutEval 4 f2436_state_r8_0_0_3_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_3_0_3]
  rfl
def f2436_state_r8_0_0_3_0_4 : CutState := ⟨13,[9248,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041]),(false,[161,4129]),(false,[266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,4130]),(false,[8258]),(false,[268,524,1036,2060,4108,8204]),(false,[]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_0_4 : frontier 4 1 f2436_state_r8_0_0_3_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_4 : cutEval 4 f2436_state_r8_0_0_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_4]
  rfl
def f2436_state_r8_0_0_3_0_5 : CutState := ⟨13,[8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_3_0_5 : frontier 4 1 f2436_state_r8_0_0_3_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_5 : cutEval 4 f2436_state_r8_0_0_3_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_5]
  rfl
def f2436_state_r8_0_0_3_0 : CutState := ⟨14,[8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_3_0 : frontier 4 1 f2436_state_r8_0_0_3_0 = [f2436_state_r8_0_0_3_0_0, f2436_state_r8_0_0_3_0_1, f2436_state_r8_0_0_3_0_2, f2436_state_r8_0_0_3_0_3, f2436_state_r8_0_0_3_0_4, f2436_state_r8_0_0_3_0_5] := by decide +kernel
theorem f2436_done_r8_0_0_3_0 : cutEval 4 f2436_state_r8_0_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0]
  simp [f2436_done_r8_0_0_3_0_0, f2436_done_r8_0_0_3_0_1, f2436_done_r8_0_0_3_0_2, f2436_done_r8_0_0_3_0_3, f2436_done_r8_0_0_3_0_4, f2436_done_r8_0_0_3_0_5]
def f2436_state_r8_0_0_3_1_0 : CutState := ⟨13,[9217,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_1_0 : frontier 4 5 f2436_state_r8_0_0_3_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_0 : cutEval 4 f2436_state_r8_0_0_3_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_3_1_0]
  rfl
end ShanDenseSearch
