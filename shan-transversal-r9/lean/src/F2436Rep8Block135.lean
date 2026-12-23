import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block134
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_3_3_2_2_0_3 : CutState := ⟨11,[4113,10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[148,276]),(false,[4132]),(false,[324]),(false,[208,1104]),(false,[])],0,10⟩
theorem f2436_children_r8_1_3_3_2_2_0_3 : frontier 4 2 f2436_state_r8_1_3_3_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0_3 : cutEval 4 f2436_state_r8_1_3_3_2_2_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_3_3_2_2_0_3]
  rfl
def f2436_state_r8_1_3_3_2_2_0_4 : CutState := ⟨11,[10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324,2116]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_3_2_2_0_4 : frontier 4 3 f2436_state_r8_1_3_3_2_2_0_4 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0_4 : cutEval 4 f2436_state_r8_1_3_3_2_2_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_1_3_3_2_2_0_4]
  rfl
def f2436_state_r8_1_3_3_2_2_0 : CutState := ⟨12,[10241,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[324,2116]),(false,[208,1104]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_3_2_2_0 : frontier 4 1 f2436_state_r8_1_3_3_2_2_0 = [f2436_state_r8_1_3_3_2_2_0_0, f2436_state_r8_1_3_3_2_2_0_1, f2436_state_r8_1_3_3_2_2_0_2, f2436_state_r8_1_3_3_2_2_0_3, f2436_state_r8_1_3_3_2_2_0_4] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_0 : cutEval 4 f2436_state_r8_1_3_3_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_2_2_0]
  simp [f2436_done_r8_1_3_3_2_2_0_0, f2436_done_r8_1_3_3_2_2_0_1, f2436_done_r8_1_3_3_2_2_0_2, f2436_done_r8_1_3_3_2_2_0_3, f2436_done_r8_1_3_3_2_2_0_4]
def f2436_state_r8_1_3_3_2_2_1 : CutState := ⟨12,[10272,9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[276]),(false,[4132]),(false,[196,324,2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_3_3_2_2_1 : frontier 4 2 f2436_state_r8_1_3_3_2_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_1 : cutEval 4 f2436_state_r8_1_3_3_2_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_1_3_3_2_2_1]
  rfl
def f2436_state_r8_1_3_3_2_2_2 : CutState := ⟨12,[9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_3_2_2_2 : frontier 4 1 f2436_state_r8_1_3_3_2_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2_2 : cutEval 4 f2436_state_r8_1_3_3_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_2_2_2]
  rfl
def f2436_state_r8_1_3_3_2_2 : CutState := ⟨13,[9224,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_3_2_2 : frontier 4 1 f2436_state_r8_1_3_3_2_2 = [f2436_state_r8_1_3_3_2_2_0, f2436_state_r8_1_3_3_2_2_1, f2436_state_r8_1_3_3_2_2_2] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_2 : cutEval 4 f2436_state_r8_1_3_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_2_2]
  simp [f2436_done_r8_1_3_3_2_2_0, f2436_done_r8_1_3_3_2_2_1, f2436_done_r8_1_3_3_2_2_2]
def f2436_state_r8_1_3_3_2_3 : CutState := ⟨13,[9232,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10272]),(false,[145,273,4113]),(false,[289,545,1057,2081,4129,8225]),(false,[138,1034,8202]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,268,1036,2060]),(false,[148,276,4116]),(false,[]),(false,[324,2116,4164]),(false,[208,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_3_3_2_3 : frontier 4 1 f2436_state_r8_1_3_3_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_3 : cutEval 4 f2436_state_r8_1_3_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_3_3_2_3]
  rfl
def f2436_state_r8_1_3_3_2_4_0 : CutState := ⟨12,[10241,9248,8708,4616,2576,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113]),(false,[161,289,545,4129]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[546]),(false,[8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[2084,4132]),(false,[324,2116]),(false,[1104]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r8_1_3_3_2_4_0 : frontier 4 4 f2436_state_r8_1_3_3_2_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_3_3_2_4_0 : cutEval 4 f2436_state_r8_1_3_3_2_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_3_3_2_4_0]
  rfl
end ShanDenseSearch
