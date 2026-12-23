import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block128
import F2436Rep8Block129
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_0_1_4_1_3 : CutState := ⟨11,[8209,10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042]),(false,[546]),(false,[578,1090]),(false,[268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336]),(false,[2144])],0,10⟩
theorem f2436_children_r8_1_3_0_1_4_1_3 : frontier 4 4 f2436_state_r8_1_3_0_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1_3 : cutEval 4 f2436_state_r8_1_3_0_1_4_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_4_1_3]
  rfl
def f2436_state_r8_1_3_0_1_4_1_4 : CutState := ⟨11,[10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r8_1_3_0_1_4_1_4 : frontier 4 4 f2436_state_r8_1_3_0_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1_4 : cutEval 4 f2436_state_r8_1_3_0_1_4_1_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_0_1_4_1_4]
  rfl
def f2436_state_r8_1_3_0_1_4_1 : CutState := ⟨12,[10248,9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r8_1_3_0_1_4_1 : frontier 4 1 f2436_state_r8_1_3_0_1_4_1 = [f2436_state_r8_1_3_0_1_4_1_0, f2436_state_r8_1_3_0_1_4_1_1, f2436_state_r8_1_3_0_1_4_1_2, f2436_state_r8_1_3_0_1_4_1_3, f2436_state_r8_1_3_0_1_4_1_4] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_1 : cutEval 4 f2436_state_r8_1_3_0_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_4_1]
  simp [f2436_done_r8_1_3_0_1_4_1_0, f2436_done_r8_1_3_0_1_4_1_1, f2436_done_r8_1_3_0_1_4_1_2, f2436_done_r8_1_3_0_1_4_1_3, f2436_done_r8_1_3_0_1_4_1_4]
def f2436_state_r8_1_3_0_1_4_2 : CutState := ⟨12,[9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_0_1_4_2 : frontier 4 1 f2436_state_r8_1_3_0_1_4_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4_2 : cutEval 4 f2436_state_r8_1_3_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_4_2]
  rfl
def f2436_state_r8_1_3_0_1_4 : CutState := ⟨13,[9248,8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[276]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_0_1_4 : frontier 4 1 f2436_state_r8_1_3_0_1_4 = [f2436_state_r8_1_3_0_1_4_0, f2436_state_r8_1_3_0_1_4_1, f2436_state_r8_1_3_0_1_4_2] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_4 : cutEval 4 f2436_state_r8_1_3_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_4]
  simp [f2436_done_r8_1_3_0_1_4_0, f2436_done_r8_1_3_0_1_4_1, f2436_done_r8_1_3_0_1_4_2]
def f2436_state_r8_1_3_0_1_5 : CutState := ⟨13,[8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_0_1_5 : frontier 4 1 f2436_state_r8_1_3_0_1_5 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_1_5 : cutEval 4 f2436_state_r8_1_3_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1_5]
  rfl
def f2436_state_r8_1_3_0_1 : CutState := ⟨14,[8708,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10241,10248,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,4176,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_0_1 : frontier 4 1 f2436_state_r8_1_3_0_1 = [f2436_state_r8_1_3_0_1_0, f2436_state_r8_1_3_0_1_1, f2436_state_r8_1_3_0_1_2, f2436_state_r8_1_3_0_1_3, f2436_state_r8_1_3_0_1_4, f2436_state_r8_1_3_0_1_5] := by decide +kernel
theorem f2436_done_r8_1_3_0_1 : cutEval 4 f2436_state_r8_1_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_0_1]
  simp [f2436_done_r8_1_3_0_1_0, f2436_done_r8_1_3_0_1_1, f2436_done_r8_1_3_0_1_2, f2436_done_r8_1_3_0_1_3, f2436_done_r8_1_3_0_1_4, f2436_done_r8_1_3_0_1_5]
def f2436_state_r8_1_3_0_2 : CutState := ⟨14,[8712,4609,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10241,10244,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608])],2,11⟩
theorem f2436_children_r8_1_3_0_2 : frontier 4 5 f2436_state_r8_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_0_2 : cutEval 4 f2436_state_r8_1_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_3_0_2]
  rfl
end ShanDenseSearch
