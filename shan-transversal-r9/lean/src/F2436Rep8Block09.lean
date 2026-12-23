import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_2_3_2_1_2 : CutState := ⟨11,[1041,10256,9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,8202]),(false,[]),(false,[290]),(false,[322,8258]),(false,[140,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[2144])],0,10⟩
theorem f2436_children_r8_0_0_2_3_2_1_2 : frontier 4 3 f2436_state_r8_0_0_2_3_2_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2_1_2 : cutEval 4 f2436_state_r8_0_0_2_3_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_2_3_2_1_2]
  rfl
def f2436_state_r8_0_0_2_3_2_1_3 : CutState := ⟨11,[4113,10256,9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034,8202]),(false,[1042]),(false,[290]),(false,[8258]),(false,[140,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r8_0_0_2_3_2_1_3 : frontier 4 3 f2436_state_r8_0_0_2_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2_1_3 : cutEval 4 f2436_state_r8_0_0_2_3_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_2_3_2_1_3]
  rfl
def f2436_state_r8_0_0_2_3_2_1_4 : CutState := ⟨11,[10256,9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[322,8258]),(false,[140,268,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_0_2_3_2_1_4 : frontier 4 3 f2436_state_r8_0_0_2_3_2_1_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2_1_4 : cutEval 4 f2436_state_r8_0_0_2_3_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_0_2_3_2_1_4]
  rfl
def f2436_state_r8_0_0_2_3_2_1 : CutState := ⟨12,[10256,9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[322,8258]),(false,[140,268,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_0_2_3_2_1 : frontier 4 1 f2436_state_r8_0_0_2_3_2_1 = [f2436_state_r8_0_0_2_3_2_1_0, f2436_state_r8_0_0_2_3_2_1_1, f2436_state_r8_0_0_2_3_2_1_2, f2436_state_r8_0_0_2_3_2_1_3, f2436_state_r8_0_0_2_3_2_1_4] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2_1 : cutEval 4 f2436_state_r8_0_0_2_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3_2_1]
  simp [f2436_done_r8_0_0_2_3_2_1_0, f2436_done_r8_0_0_2_3_2_1_1, f2436_done_r8_0_0_2_3_2_1_2, f2436_done_r8_0_0_2_3_2_1_3, f2436_done_r8_0_0_2_3_2_1_4]
def f2436_state_r8_0_0_2_3_2_2 : CutState := ⟨12,[9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[290,1058]),(false,[322,8258]),(false,[140,268,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_2_3_2_2 : frontier 4 1 f2436_state_r8_0_0_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2_2 : cutEval 4 f2436_state_r8_0_0_2_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3_2_2]
  rfl
def f2436_state_r8_0_0_2_3_2 : CutState := ⟨13,[9220,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[290,1058]),(false,[322,8258]),(false,[140,268,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_2_3_2 : frontier 4 1 f2436_state_r8_0_0_2_3_2 = [f2436_state_r8_0_0_2_3_2_0, f2436_state_r8_0_0_2_3_2_1, f2436_state_r8_0_0_2_3_2_2] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_2 : cutEval 4 f2436_state_r8_0_0_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3_2]
  simp [f2436_done_r8_0_0_2_3_2_0, f2436_done_r8_0_0_2_3_2_1, f2436_done_r8_0_0_2_3_2_2]
def f2436_state_r8_0_0_2_3_3 : CutState := ⟨13,[9224,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,2060]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r8_0_0_2_3_3 : frontier 4 5 f2436_state_r8_0_0_2_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_3 : cutEval 4 f2436_state_r8_0_0_2_3_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_2_3_3]
  rfl
def f2436_state_r8_0_0_2_3_4 : CutState := ⟨13,[9232,8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[]),(false,[290,1058]),(false,[322,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[1120])],1,11⟩
theorem f2436_children_r8_0_0_2_3_4 : frontier 4 1 f2436_state_r8_0_0_2_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_4 : cutEval 4 f2436_state_r8_0_0_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3_4]
  rfl
end ShanDenseSearch
