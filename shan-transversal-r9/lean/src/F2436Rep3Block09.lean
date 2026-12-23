import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block08
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_1_1_2_4 : CutState := ⟨13,[8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r3_0_1_1_2_4 : frontier 4 1 f2436_state_r3_0_1_1_2_4 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_4 : cutEval 4 f2436_state_r3_0_1_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2_4]
  rfl
def f2436_state_r3_0_1_1_2 : CutState := ⟨14,[8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10242,10248,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,1104,2128,4176]),(false,[608,1120])],2,11⟩
theorem f2436_children_r3_0_1_1_2 : frontier 4 1 f2436_state_r3_0_1_1_2 = [f2436_state_r3_0_1_1_2_0, f2436_state_r3_0_1_1_2_1, f2436_state_r3_0_1_1_2_2, f2436_state_r3_0_1_1_2_3, f2436_state_r3_0_1_1_2_4] := by decide +kernel
theorem f2436_done_r3_0_1_1_2 : cutEval 4 f2436_state_r3_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2]
  simp [f2436_done_r3_0_1_1_2_0, f2436_done_r3_0_1_1_2_1, f2436_done_r3_0_1_1_2_2, f2436_done_r3_0_1_1_2_3, f2436_done_r3_0_1_1_2_4]
def f2436_state_r3_0_1_1_3_0_0 : CutState := ⟨12,[10248,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034]),(false,[1042,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,1036]),(false,[532]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_1_1_3_0_0 : frontier 4 4 f2436_state_r3_0_1_1_3_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_0 : cutEval 4 f2436_state_r3_0_1_1_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_1_1_3_0_0]
  rfl
def f2436_state_r3_0_1_1_3_0_1_0 : CutState := ⟨11,[145,10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[194,322,8258]),(false,[140]),(false,[532]),(false,[2084]),(false,[196,4164]),(false,[592,1104]),(false,[])],0,10⟩
theorem f2436_children_r3_0_1_1_3_0_1_0 : frontier 4 3 f2436_state_r3_0_1_1_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1_0 : cutEval 4 f2436_state_r3_0_1_1_3_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_1_1_3_0_1_0]
  rfl
def f2436_state_r3_0_1_1_3_0_1_1 : CutState := ⟨11,[529,10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[]),(false,[2084]),(false,[196,2116,4164]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r3_0_1_1_3_0_1_1 : frontier 4 2 f2436_state_r3_0_1_1_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1_1 : cutEval 4 f2436_state_r3_0_1_1_3_0_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_3_0_1_1]
  rfl
def f2436_state_r3_0_1_1_3_0_1_2 : CutState := ⟨11,[1041,10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,266,1034,8202]),(false,[]),(false,[290]),(false,[322,8258]),(false,[1036,2060]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[592]),(false,[])],0,10⟩
theorem f2436_children_r3_0_1_1_3_0_1_2 : frontier 4 1 f2436_state_r3_0_1_1_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1_2 : cutEval 4 f2436_state_r3_0_1_1_3_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_3_0_1_2]
  rfl
def f2436_state_r3_0_1_1_3_0_1_3 : CutState := ⟨11,[4113,10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034,8202]),(false,[1042]),(false,[290]),(false,[194,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[196,2116,4164]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r3_0_1_1_3_0_1_3 : frontier 4 4 f2436_state_r3_0_1_1_3_0_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1_3 : cutEval 4 f2436_state_r3_0_1_1_3_0_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_1_1_3_0_1_3]
  rfl
def f2436_state_r3_0_1_1_3_0_1_4 : CutState := ⟨11,[10256,6146,8736,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042]),(false,[290]),(false,[194,322,8258]),(false,[140,1036,2060]),(false,[532]),(false,[2084]),(false,[196,2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_1_1_3_0_1_4 : frontier 4 3 f2436_state_r3_0_1_1_3_0_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_3_0_1_4 : cutEval 4 f2436_state_r3_0_1_1_3_0_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_1_1_3_0_1_4]
  rfl
end ShanDenseSearch
