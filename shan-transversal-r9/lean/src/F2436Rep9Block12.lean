import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_1_0_1_4_0 : CutState := ⟨12,[10248,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[274,1042,8210]),(false,[162,290]),(false,[322,8258]),(false,[140,1036]),(false,[532]),(false,[548,2084]),(false,[2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_1_0_1_4_0 : frontier 4 4 f2436_state_r9_0_1_0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_0 : cutEval 4 f2436_state_r9_0_1_0_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_1_0_1_4_0]
  rfl
def f2436_state_r9_0_1_0_1_4_1_0 : CutState := ⟨11,[145,10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[290]),(false,[8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r9_0_1_0_1_4_1_0 : frontier 4 1 f2436_state_r9_0_1_0_1_4_1_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1_0 : cutEval 4 f2436_state_r9_0_1_0_1_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_4_1_0]
  rfl
def f2436_state_r9_0_1_0_1_4_1_1 : CutState := ⟨11,[529,10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[]),(false,[2084]),(false,[2116,4164]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r9_0_1_0_1_4_1_1 : frontier 4 2 f2436_state_r9_0_1_0_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1_1 : cutEval 4 f2436_state_r9_0_1_0_1_4_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_0_1_4_1_1]
  rfl
def f2436_state_r9_0_1_0_1_4_1_2 : CutState := ⟨11,[1041,10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r9_0_1_0_1_4_1_2 : frontier 4 3 f2436_state_r9_0_1_0_1_4_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1_2 : cutEval 4 f2436_state_r9_0_1_0_1_4_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_4_1_2]
  rfl
def f2436_state_r9_0_1_0_1_4_1_3 : CutState := ⟨11,[4113,10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[290]),(false,[322,8258]),(false,[1036]),(false,[532]),(false,[2084]),(false,[4164]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r9_0_1_0_1_4_1_3 : frontier 4 3 f2436_state_r9_0_1_0_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1_3 : cutEval 4 f2436_state_r9_0_1_0_1_4_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_4_1_3]
  rfl
def f2436_state_r9_0_1_0_1_4_1_4 : CutState := ⟨11,[10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_1_0_1_4_1_4 : frontier 4 3 f2436_state_r9_0_1_0_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1_4 : cutEval 4 f2436_state_r9_0_1_0_1_4_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_4_1_4]
  rfl
def f2436_state_r9_0_1_0_1_4_1 : CutState := ⟨12,[10256,9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274,1042]),(false,[290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r9_0_1_0_1_4_1 : frontier 4 1 f2436_state_r9_0_1_0_1_4_1 = [f2436_state_r9_0_1_0_1_4_1_0, f2436_state_r9_0_1_0_1_4_1_1, f2436_state_r9_0_1_0_1_4_1_2, f2436_state_r9_0_1_0_1_4_1_3, f2436_state_r9_0_1_0_1_4_1_4] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_1 : cutEval 4 f2436_state_r9_0_1_0_1_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_4_1]
  simp [f2436_done_r9_0_1_0_1_4_1_0, f2436_done_r9_0_1_0_1_4_1_1, f2436_done_r9_0_1_0_1_4_1_2, f2436_done_r9_0_1_0_1_4_1_3, f2436_done_r9_0_1_0_1_4_1_4]
def f2436_state_r9_0_1_0_1_4_2 : CutState := ⟨12,[9248,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274,1042,8210]),(false,[162,290]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[548,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r9_0_1_0_1_4_2 : frontier 4 1 f2436_state_r9_0_1_0_1_4_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_4_2 : cutEval 4 f2436_state_r9_0_1_0_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_4_2]
  rfl
end ShanDenseSearch
