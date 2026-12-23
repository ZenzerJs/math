import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block133
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_3_0_5 : CutState := ⟨13,[8705,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_3_0_5 : frontier 4 1 f2436_state_r8_1_3_3_0_5 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_0_5 : cutEval 4 f2436_state_r8_1_3_3_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_0_5]
  rfl
def f2436_state_r8_1_3_3_0 : CutState := ⟨14,[8705,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9224,9232,9248]),(true,[10244,10248,10272]),(false,[145,273,1041,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,8202]),(false,[146,1042,4114,8210]),(false,[546,4130]),(false,[578,1090,8258]),(false,[140,268,1036,2060,8204]),(false,[148,276,4116,8212]),(false,[2084,4132]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_3_0 : frontier 4 1 f2436_state_r8_1_3_3_0 = [f2436_state_r8_1_3_3_0_0, f2436_state_r8_1_3_3_0_1, f2436_state_r8_1_3_3_0_2, f2436_state_r8_1_3_3_0_3, f2436_state_r8_1_3_3_0_4, f2436_state_r8_1_3_3_0_5] := by decide +kernel
theorem f2436_done_r8_1_3_3_0 : cutEval 4 f2436_state_r8_1_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_0]
  simp [f2436_done_r8_1_3_3_0_0, f2436_done_r8_1_3_3_0_1, f2436_done_r8_1_3_3_0_2, f2436_done_r8_1_3_3_0_3, f2436_done_r8_1_3_3_0_4, f2436_done_r8_1_3_3_0_5]
def f2436_state_r8_1_3_3_1 : CutState := ⟨14,[8706,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10241,10244,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[4130]),(false,[194,1090,4162]),(false,[140,268,1036,2060,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[208,1104,4176]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r8_1_3_3_1 : frontier 4 3 f2436_state_r8_1_3_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_1 : cutEval 4 f2436_state_r8_1_3_3_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_3_1]
  rfl
def f2436_state_r8_1_3_3_2_0 : CutState := ⟨13,[9217,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[276,4116]),(false,[2084,4132]),(false,[324]),(false,[1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_3_2_0 : frontier 4 5 f2436_state_r8_1_3_3_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_0 : cutEval 4 f2436_state_r8_1_3_3_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_3_3_2_0]
  rfl
def f2436_state_r8_1_3_3_2_1 : CutState := ⟨13,[9218,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276]),(false,[]),(false,[196,324]),(false,[208,1104,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_3_3_2_1 : frontier 4 1 f2436_state_r8_1_3_3_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_1 : cutEval 4 f2436_state_r8_1_3_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_2_1]
  rfl
def f2436_state_r8_1_3_3_2_2_0_0 : CutState := ⟨11,[145,10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[276,4116]),(false,[2084]),(false,[324,2116]),(false,[1104]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_3_2_2_0_0 : frontier 4 2 f2436_state_r8_1_3_3_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0_0 : cutEval 4 f2436_state_r8_1_3_3_2_2_0_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_3_3_2_2_0_0]
  rfl
def f2436_state_r8_1_3_3_2_2_0_1 : CutState := ⟨11,[273,10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,2060]),(false,[148,4116]),(false,[2084,4132]),(false,[324,2116]),(false,[208,1104]),(false,[608])],0,10⟩
theorem f2436_children_r8_1_3_3_2_2_0_1 : frontier 4 3 f2436_state_r8_1_3_3_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0_1 : cutEval 4 f2436_state_r8_1_3_3_2_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_3_2_2_0_1]
  rfl
def f2436_state_r8_1_3_3_2_2_0_2 : CutState := ⟨11,[1041,10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,4129]),(false,[138]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324,2116]),(false,[208]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_3_2_2_0_2 : frontier 4 2 f2436_state_r8_1_3_3_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0_2 : cutEval 4 f2436_state_r8_1_3_3_2_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_3_3_2_2_0_2]
  rfl
end ShanDenseSearch
