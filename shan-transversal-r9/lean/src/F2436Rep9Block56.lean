import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block55
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_4_3_0_1_2 : CutState := ⟨12,[9218,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_4_3_0_1_2 : frontier 4 1 f2436_state_r9_0_4_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_1_2 : cutEval 4 f2436_state_r9_0_4_3_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_4_3_0_1_2]
  rfl
def f2436_state_r9_0_4_3_0_1 : CutState := ⟨13,[9218,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274]),(false,[546,2082]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[548]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_4_3_0_1 : frontier 4 1 f2436_state_r9_0_4_3_0_1 = [f2436_state_r9_0_4_3_0_1_0, f2436_state_r9_0_4_3_0_1_1, f2436_state_r9_0_4_3_0_1_2] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_1 : cutEval 4 f2436_state_r9_0_4_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_4_3_0_1]
  simp [f2436_done_r9_0_4_3_0_1_0, f2436_done_r9_0_4_3_0_1_1, f2436_done_r9_0_4_3_0_1_2]
def f2436_state_r9_0_4_3_0_2_0 : CutState := ⟨12,[10242,9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,4106]),(false,[146,274,1042]),(false,[546]),(false,[]),(false,[140,268,524,2060,4108]),(false,[276]),(false,[2084]),(false,[2116]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r9_0_4_3_0_2_0 : frontier 4 4 f2436_state_r9_0_4_3_0_2_0 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_2_0 : cutEval 4 f2436_state_r9_0_4_3_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_4_3_0_2_0]
  rfl
def f2436_state_r9_0_4_3_0_2_1 : CutState := ⟨12,[10248,9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,4106]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,524,4108]),(false,[148,276]),(false,[548,2084]),(false,[196,2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_4_3_0_2_1 : frontier 4 4 f2436_state_r9_0_4_3_0_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_2_1 : cutEval 4 f2436_state_r9_0_4_3_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_4_3_0_2_1]
  rfl
def f2436_state_r9_0_4_3_0_2_2 : CutState := ⟨12,[9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276]),(false,[548,2084]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_4_3_0_2_2 : frontier 4 1 f2436_state_r9_0_4_3_0_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_2_2 : cutEval 4 f2436_state_r9_0_4_3_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_4_3_0_2_2]
  rfl
def f2436_state_r9_0_4_3_0_2 : CutState := ⟨13,[9220,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[546]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276]),(false,[548,2084]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_4_3_0_2 : frontier 4 1 f2436_state_r9_0_4_3_0_2 = [f2436_state_r9_0_4_3_0_2_0, f2436_state_r9_0_4_3_0_2_1, f2436_state_r9_0_4_3_0_2_2] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_2 : cutEval 4 f2436_state_r9_0_4_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_4_3_0_2]
  simp [f2436_done_r9_0_4_3_0_2_0, f2436_done_r9_0_4_3_0_2_1, f2436_done_r9_0_4_3_0_2_2]
def f2436_state_r9_0_4_3_0_3_0_0 : CutState := ⟨11,[145,10242,9224,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266,522,4106]),(false,[274,1042]),(false,[546,4130]),(false,[194,4162]),(false,[140,268,2060,4108]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[336,1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r9_0_4_3_0_3_0_0 : frontier 4 3 f2436_state_r9_0_4_3_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_3_0_0 : cutEval 4 f2436_state_r9_0_4_3_0_3_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_4_3_0_3_0_0]
  rfl
def f2436_state_r9_0_4_3_0_3_0_1 : CutState := ⟨11,[1041,10242,9224,4609,2576,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,522,4106]),(false,[146,274]),(false,[546,4130]),(false,[194,4162]),(false,[140,268,524,2060]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[208,336,8272]),(false,[608])],0,10⟩
theorem f2436_children_r9_0_4_3_0_3_0_1 : frontier 4 4 f2436_state_r9_0_4_3_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r9_0_4_3_0_3_0_1 : cutEval 4 f2436_state_r9_0_4_3_0_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_4_3_0_3_0_1]
  rfl
end ShanDenseSearch
