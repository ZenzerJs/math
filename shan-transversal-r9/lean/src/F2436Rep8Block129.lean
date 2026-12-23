import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block128
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_0_1_2_1 : CutState := ⟨12,[10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057]),(false,[138,522,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276]),(false,[4132]),(false,[2116,4164]),(false,[336,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_0_1_2_1 : frontier 4 1 f2436_state_r8_1_3_0_1_2_1 = [f2436_state_r8_1_3_0_1_2_1_0, f2436_state_r8_1_3_0_1_2_1_1, f2436_state_r8_1_3_0_1_2_1_2, f2436_state_r8_1_3_0_1_2_1_3, f2436_state_r8_1_3_0_1_2_1_4] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1 : cutEval 4 f2436_state_r8_1_3_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_2_1]
  simp [f2436_done_r8_1_3_0_1_2_1_0, f2436_done_r8_1_3_0_1_2_1_1, f2436_done_r8_1_3_0_1_2_1_2, f2436_done_r8_1_3_0_1_2_1_3, f2436_done_r8_1_3_0_1_2_1_4]
def f2436_state_r8_1_3_0_1_2_2 : CutState := ⟨12,[9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_0_1_2_2 : frontier 4 1 f2436_state_r8_1_3_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_2 : cutEval 4 f2436_state_r8_1_3_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_2_2]
  rfl
def f2436_state_r8_1_3_0_1_2 : CutState := ⟨13,[9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_0_1_2 : frontier 4 1 f2436_state_r8_1_3_0_1_2 = [f2436_state_r8_1_3_0_1_2_0, f2436_state_r8_1_3_0_1_2_1, f2436_state_r8_1_3_0_1_2_2] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2 : cutEval 4 f2436_state_r8_1_3_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_2]
  simp [f2436_done_r8_1_3_0_1_2_0, f2436_done_r8_1_3_0_1_2_1, f2436_done_r8_1_3_0_1_2_2]
def f2436_state_r8_1_3_0_1_3 : CutState := ⟨13,[9232,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[148,276,4116]),(false,[]),(false,[2116,4164]),(false,[208,336,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_0_1_3 : frontier 4 1 f2436_state_r8_1_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_3 : cutEval 4 f2436_state_r8_1_3_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_3]
  rfl
def f2436_state_r8_1_3_0_1_4_0 : CutState := ⟨12,[10241,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116]),(false,[336,1104,8272]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r8_1_3_0_1_4_0 : frontier 4 5 f2436_state_r8_1_3_0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_0 : cutEval 4 f2436_state_r8_1_3_0_1_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_3_0_1_4_0]
  rfl
def f2436_state_r8_1_3_0_1_4_1_0 : CutState := ⟨11,[145,10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[289,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[]),(false,[1090]),(false,[268,1036]),(false,[276]),(false,[2084,4132]),(false,[2116]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_0_1_4_1_0 : frontier 4 1 f2436_state_r8_1_3_0_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1_0 : cutEval 4 f2436_state_r8_1_3_0_1_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_4_1_0]
  rfl
def f2436_state_r8_1_3_0_1_4_1_1 : CutState := ⟨11,[273,10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,522,1034]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,4108]),(false,[]),(false,[2084,4132]),(false,[2116,4164]),(false,[8272]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_3_0_1_4_1_1 : frontier 4 3 f2436_state_r8_1_3_0_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1_1 : cutEval 4 f2436_state_r8_1_3_0_1_4_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_0_1_4_1_1]
  rfl
def f2436_state_r8_1_3_0_1_4_1_2 : CutState := ⟨11,[1041,10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,4108]),(false,[276]),(false,[2084]),(false,[2116]),(false,[336,8272]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_3_0_1_4_1_2 : frontier 4 4 f2436_state_r8_1_3_0_1_4_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1_2 : cutEval 4 f2436_state_r8_1_3_0_1_4_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_4_1_2]
  rfl
end ShanDenseSearch
