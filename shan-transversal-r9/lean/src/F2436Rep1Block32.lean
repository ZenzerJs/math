import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block31
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_0_1_1_3_0_1 : CutState := ⟨11,[1041,10248,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081,4129]),(false,[138,1034]),(false,[530,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276]),(false,[292,2084]),(false,[324,2116]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r1_1_0_1_1_3_0_1 : frontier 4 4 f2436_state_r1_1_0_1_1_3_0_1 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_0_1 : cutEval 4 f2436_state_r1_1_0_1_1_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_1_0_1_1_3_0_1]
  rfl
def f2436_state_r1_1_0_1_1_3_0_2 : CutState := ⟨11,[2065,10248,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[1034]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r1_1_0_1_1_3_0_2 : frontier 4 3 f2436_state_r1_1_0_1_1_3_0_2 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_0_2 : cutEval 4 f2436_state_r1_1_0_1_1_3_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_0_1_1_3_0_2]
  rfl
def f2436_state_r1_1_0_1_1_3_0_3 : CutState := ⟨11,[4113,10248,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[8258]),(false,[268,1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[324]),(false,[]),(false,[2144])],0,10⟩
theorem f2436_children_r1_1_0_1_1_3_0_3 : frontier 4 3 f2436_state_r1_1_0_1_1_3_0_3 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_0_3 : cutEval 4 f2436_state_r1_1_0_1_1_3_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_0_1_1_3_0_3]
  rfl
def f2436_state_r1_1_0_1_1_3_0_4 : CutState := ⟨11,[10248,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[324,2116]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r1_1_0_1_1_3_0_4 : frontier 4 1 f2436_state_r1_1_0_1_1_3_0_4 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_0_4 : cutEval 4 f2436_state_r1_1_0_1_1_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_1_1_3_0_4]
  rfl
def f2436_state_r1_1_0_1_1_3_0 : CutState := ⟨12,[10248,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[324,2116]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r1_1_0_1_1_3_0 : frontier 4 1 f2436_state_r1_1_0_1_1_3_0 = [f2436_state_r1_1_0_1_1_3_0_0, f2436_state_r1_1_0_1_1_3_0_1, f2436_state_r1_1_0_1_1_3_0_2, f2436_state_r1_1_0_1_1_3_0_3, f2436_state_r1_1_0_1_1_3_0_4] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_0 : cutEval 4 f2436_state_r1_1_0_1_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_1_1_3_0]
  simp [f2436_done_r1_1_0_1_1_3_0_0, f2436_done_r1_1_0_1_1_3_0_1, f2436_done_r1_1_0_1_1_3_0_2, f2436_done_r1_1_0_1_1_3_0_3, f2436_done_r1_1_0_1_1_3_0_4]
def f2436_state_r1_1_0_1_1_3_1 : CutState := ⟨12,[10256,9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[530,1042]),(false,[]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[292,2084]),(false,[324,2116]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r1_1_0_1_1_3_1 : frontier 4 4 f2436_state_r1_1_0_1_1_3_1 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_1 : cutEval 4 f2436_state_r1_1_0_1_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_1_0_1_1_3_1]
  rfl
def f2436_state_r1_1_0_1_1_3_2 : CutState := ⟨12,[9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(false,[529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[324,2116]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r1_1_0_1_1_3_2 : frontier 4 1 f2436_state_r1_1_0_1_1_3_2 = [] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3_2 : cutEval 4 f2436_state_r1_1_0_1_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_1_1_3_2]
  rfl
def f2436_state_r1_1_0_1_1_3 : CutState := ⟨13,[9248,8708,4616,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[529,1041,2065,4113]),(false,[161,545,2081,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546]),(false,[1090,8258]),(false,[140,268,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[324,2116]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r1_1_0_1_1_3 : frontier 4 1 f2436_state_r1_1_0_1_1_3 = [f2436_state_r1_1_0_1_1_3_0, f2436_state_r1_1_0_1_1_3_1, f2436_state_r1_1_0_1_1_3_2] := by decide +kernel
theorem f2436_done_r1_1_0_1_1_3 : cutEval 4 f2436_state_r1_1_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_0_1_1_3]
  simp [f2436_done_r1_1_0_1_1_3_0, f2436_done_r1_1_0_1_1_3_1, f2436_done_r1_1_0_1_1_3_2]
end ShanDenseSearch
