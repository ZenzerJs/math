import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block11
import F2436Rep8Block12
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_3_1_2 : CutState := ⟨13,[9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_1_2 : frontier 4 1 f2436_state_r8_0_0_3_1_2 = [f2436_state_r8_0_0_3_1_2_0, f2436_state_r8_0_0_3_1_2_1, f2436_state_r8_0_0_3_1_2_2] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2 : cutEval 4 f2436_state_r8_0_0_3_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_2]
  simp [f2436_done_r8_0_0_3_1_2_0, f2436_done_r8_0_0_3_1_2_1, f2436_done_r8_0_0_3_1_2_2]
def f2436_state_r8_0_0_3_1_3 : CutState := ⟨13,[9232,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_1_3 : frontier 4 1 f2436_state_r8_0_0_3_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_3 : cutEval 4 f2436_state_r8_0_0_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_3]
  rfl
def f2436_state_r8_0_0_3_1_4 : CutState := ⟨13,[9248,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,8209]),(false,[161,545,4129]),(false,[266,1034,4106,8202]),(false,[1042,8210]),(false,[]),(false,[8258]),(false,[268,1036,2060,4108]),(false,[]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_1_4 : frontier 4 1 f2436_state_r8_0_0_3_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_4 : cutEval 4 f2436_state_r8_0_0_3_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_4]
  rfl
def f2436_state_r8_0_0_3_1_5 : CutState := ⟨13,[8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_3_1_5 : frontier 4 1 f2436_state_r8_0_0_3_1_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_5 : cutEval 4 f2436_state_r8_0_0_3_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_5]
  rfl
def f2436_state_r8_0_0_3_1 : CutState := ⟨14,[8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_3_1 : frontier 4 1 f2436_state_r8_0_0_3_1 = [f2436_state_r8_0_0_3_1_0, f2436_state_r8_0_0_3_1_1, f2436_state_r8_0_0_3_1_2, f2436_state_r8_0_0_3_1_3, f2436_state_r8_0_0_3_1_4, f2436_state_r8_0_0_3_1_5] := by decide +kernel
theorem f2436_done_r8_0_0_3_1 : cutEval 4 f2436_state_r8_0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1]
  simp [f2436_done_r8_0_0_3_1_0, f2436_done_r8_0_0_3_1_1, f2436_done_r8_0_0_3_1_2, f2436_done_r8_0_0_3_1_3, f2436_done_r8_0_0_3_1_4, f2436_done_r8_0_0_3_1_5]
def f2436_state_r8_0_0_3_2_0 : CutState := ⟨13,[9217,8712,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145]),(false,[161,545,4129]),(false,[138,266,1034,4106]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,8258]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_2_0 : frontier 4 6 f2436_state_r8_0_0_3_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_2_0 : cutEval 4 f2436_state_r8_0_0_3_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_0_3_2_0]
  rfl
def f2436_state_r8_0_0_3_2_1 : CutState := ⟨13,[9218,8712,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[146,274]),(false,[162,4130]),(false,[194,322,4162]),(false,[268,1036,2060,4108]),(false,[]),(false,[548]),(false,[]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_2_1 : frontier 4 1 f2436_state_r8_0_0_3_2_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_2_1 : cutEval 4 f2436_state_r8_0_0_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_2_1]
  rfl
def f2436_state_r8_0_0_3_2_2_0 : CutState := ⟨12,[10256,9220,8712,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[266,1034,4106]),(false,[146,274,1042]),(false,[]),(false,[322,8258]),(false,[140,268,2060,4108]),(false,[]),(false,[2084]),(false,[2116,4164]),(false,[1104]),(false,[])],0,11⟩
theorem f2436_children_r8_0_0_3_2_2_0 : frontier 4 1 f2436_state_r8_0_0_3_2_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_2_2_0 : cutEval 4 f2436_state_r8_0_0_3_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_2_2_0]
  rfl
end ShanDenseSearch
