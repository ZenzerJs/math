import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_3_1_1 : CutState := ⟨13,[9218,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[]),(false,[]),(false,[]),(false,[268,1036,2060,4108]),(false,[]),(false,[]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_1_1 : frontier 4 1 f2436_state_r8_0_0_3_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_1 : cutEval 4 f2436_state_r8_0_0_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_1]
  rfl
def f2436_state_r8_0_0_3_1_2_0 : CutState := ⟨12,[10256,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[1042]),(false,[]),(false,[8258]),(false,[140,268,2060,4108]),(false,[]),(false,[2084]),(false,[2116,4164]),(false,[208,336,1104]),(false,[])],0,11⟩
theorem f2436_children_r8_0_0_3_1_2_0 : frontier 4 1 f2436_state_r8_0_0_3_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_0 : cutEval 4 f2436_state_r8_0_0_3_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_2_0]
  rfl
def f2436_state_r8_0_0_3_1_2_1_0 : CutState := ⟨11,[145,10272,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,266,4106]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[]),(false,[2116]),(false,[336,8272]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_0_3_1_2_1_0 : frontier 4 3 f2436_state_r8_0_0_3_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_1_0 : cutEval 4 f2436_state_r8_0_0_3_1_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_3_1_2_1_0]
  rfl
def f2436_state_r8_0_0_3_1_2_1_1 : CutState := ⟨11,[1041,10272,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,2060]),(false,[2068]),(false,[4132]),(false,[2116]),(false,[336,8272]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_0_3_1_2_1_1 : frontier 4 4 f2436_state_r8_0_0_3_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_1_1 : cutEval 4 f2436_state_r8_0_0_3_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_3_1_2_1_1]
  rfl
def f2436_state_r8_0_0_3_1_2_1_2 : CutState := ⟨11,[8209,10272,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[]),(false,[1058]),(false,[8258]),(false,[268,2060,4108]),(false,[2068]),(false,[4132]),(false,[2116,4164]),(false,[336]),(false,[608,1120])],0,10⟩
theorem f2436_children_r8_0_0_3_1_2_1_2 : frontier 4 3 f2436_state_r8_0_0_3_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_1_2 : cutEval 4 f2436_state_r8_0_0_3_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_3_1_2_1_2]
  rfl
def f2436_state_r8_0_0_3_1_2_1_3 : CutState := ⟨11,[10272,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[4132]),(false,[2116,4164]),(false,[336,8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_3_1_2_1_3 : frontier 4 3 f2436_state_r8_0_0_3_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_1_3 : cutEval 4 f2436_state_r8_0_0_3_1_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_3_1_2_1_3]
  rfl
def f2436_state_r8_0_0_3_1_2_1 : CutState := ⟨12,[10272,9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,545,1057,4129]),(false,[138,266,4106]),(false,[8210]),(false,[1058]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[4132]),(false,[2116,4164]),(false,[336,8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_0_0_3_1_2_1 : frontier 4 1 f2436_state_r8_0_0_3_1_2_1 = [f2436_state_r8_0_0_3_1_2_1_0, f2436_state_r8_0_0_3_1_2_1_1, f2436_state_r8_0_0_3_1_2_1_2, f2436_state_r8_0_0_3_1_2_1_3] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_1 : cutEval 4 f2436_state_r8_0_0_3_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_2_1]
  simp [f2436_done_r8_0_0_3_1_2_1_0, f2436_done_r8_0_0_3_1_2_1_1, f2436_done_r8_0_0_3_1_2_1_2, f2436_done_r8_0_0_3_1_2_1_3]
def f2436_state_r8_0_0_3_1_2_2 : CutState := ⟨12,[9224,8708,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,4106]),(false,[1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,2060,4108]),(false,[2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_0_0_3_1_2_2 : frontier 4 1 f2436_state_r8_0_0_3_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_1_2_2 : cutEval 4 f2436_state_r8_0_0_3_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_1_2_2]
  rfl
end ShanDenseSearch
