import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_0_1_0 : CutState := ⟨13,[9217,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_0_1_0 : frontier 4 5 f2436_state_r8_1_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_0 : cutEval 4 f2436_state_r8_1_3_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_3_0_1_0]
  rfl
def f2436_state_r8_1_3_0_1_1 : CutState := ⟨13,[9218,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[]),(false,[]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_0_1_1 : frontier 4 1 f2436_state_r8_1_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_1 : cutEval 4 f2436_state_r8_1_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_1]
  rfl
def f2436_state_r8_1_3_0_1_2_0 : CutState := ⟨12,[10241,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060,4108]),(false,[276,4116]),(false,[2084,4132]),(false,[2116]),(false,[336,1104,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_0_1_2_0 : frontier 4 4 f2436_state_r8_1_3_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_0 : cutEval 4 f2436_state_r8_1_3_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_2_0]
  rfl
def f2436_state_r8_1_3_0_1_2_1_0 : CutState := ⟨11,[145,10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057]),(false,[138,4106]),(false,[8210]),(false,[546]),(false,[1090]),(false,[140,268,2060,4108]),(false,[276]),(false,[]),(false,[2116]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_0_1_2_1_0 : frontier 4 1 f2436_state_r8_1_3_0_1_2_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1_0 : cutEval 4 f2436_state_r8_1_3_0_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_2_1_0]
  rfl
def f2436_state_r8_1_3_0_1_2_1_1 : CutState := ⟨11,[273,10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[]),(false,[4132]),(false,[2116,4164]),(false,[8272]),(false,[608])],0,10⟩
theorem f2436_children_r8_1_3_0_1_2_1_1 : frontier 4 4 f2436_state_r8_1_3_0_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1_1 : cutEval 4 f2436_state_r8_1_3_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_2_1_1]
  rfl
def f2436_state_r8_1_3_0_1_2_1_2 : CutState := ⟨11,[1041,10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060]),(false,[276]),(false,[4132]),(false,[2116]),(false,[336,8272]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_0_1_2_1_2 : frontier 4 3 f2436_state_r8_1_3_0_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1_2 : cutEval 4 f2436_state_r8_1_3_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_0_1_2_1_2]
  rfl
def f2436_state_r8_1_3_0_1_2_1_3 : CutState := ⟨11,[8209,10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276]),(false,[4132]),(false,[2116,4164]),(false,[336]),(false,[608])],0,10⟩
theorem f2436_children_r8_1_3_0_1_2_1_3 : frontier 4 3 f2436_state_r8_1_3_0_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1_3 : cutEval 4 f2436_state_r8_1_3_0_1_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_0_1_2_1_3]
  rfl
def f2436_state_r8_1_3_0_1_2_1_4 : CutState := ⟨11,[10272,9224,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276]),(false,[4132]),(false,[2116,4164]),(false,[336,8272]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_0_1_2_1_4 : frontier 4 4 f2436_state_r8_1_3_0_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_2_1_4 : cutEval 4 f2436_state_r8_1_3_0_1_2_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_2_1_4]
  rfl
end ShanDenseSearch
