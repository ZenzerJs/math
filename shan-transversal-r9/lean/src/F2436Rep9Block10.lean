import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_1_0_1_2_1_1 : CutState := ⟨11,[529,10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[266]),(false,[274,8210]),(false,[162,290,1058]),(false,[322,8258]),(false,[2060]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[224,1120])],0,10⟩
theorem f2436_children_r9_0_1_0_1_2_1_1 : frontier 4 3 f2436_state_r9_0_1_0_1_2_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1_1 : cutEval 4 f2436_state_r9_0_1_0_1_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_2_1_1]
  rfl
def f2436_state_r9_0_1_0_1_2_1_2 : CutState := ⟨11,[1041,10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266]),(false,[274,8210]),(false,[290,1058]),(false,[8258]),(false,[140,2060]),(false,[2068]),(false,[548,4132]),(false,[2116]),(false,[]),(false,[608,1120])],0,10⟩
theorem f2436_children_r9_0_1_0_1_2_1_2 : frontier 4 3 f2436_state_r9_0_1_0_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1_2 : cutEval 4 f2436_state_r9_0_1_0_1_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_2_1_2]
  rfl
def f2436_state_r9_0_1_0_1_2_1_3 : CutState := ⟨11,[4113,10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266]),(false,[274,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068]),(false,[548,4132]),(false,[4164]),(false,[]),(false,[])],0,10⟩
theorem f2436_children_r9_0_1_0_1_2_1_3 : frontier 4 1 f2436_state_r9_0_1_0_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1_3 : cutEval 4 f2436_state_r9_0_1_0_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_2_1_3]
  rfl
def f2436_state_r9_0_1_0_1_2_1_4 : CutState := ⟨11,[8209,10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266]),(false,[274]),(false,[162,1058]),(false,[194,8258]),(false,[2060]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[608,1120])],0,10⟩
theorem f2436_children_r9_0_1_0_1_2_1_4 : frontier 4 3 f2436_state_r9_0_1_0_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1_4 : cutEval 4 f2436_state_r9_0_1_0_1_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_2_1_4]
  rfl
def f2436_state_r9_0_1_0_1_2_1_5 : CutState := ⟨11,[10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266]),(false,[274,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r9_0_1_0_1_2_1_5 : frontier 4 1 f2436_state_r9_0_1_0_1_2_1_5 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1_5 : cutEval 4 f2436_state_r9_0_1_0_1_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_2_1_5]
  rfl
def f2436_state_r9_0_1_0_1_2_1 : CutState := ⟨12,[10272,9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266]),(false,[274,8210]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,2060]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r9_0_1_0_1_2_1 : frontier 4 1 f2436_state_r9_0_1_0_1_2_1 = [f2436_state_r9_0_1_0_1_2_1_0, f2436_state_r9_0_1_0_1_2_1_1, f2436_state_r9_0_1_0_1_2_1_2, f2436_state_r9_0_1_0_1_2_1_3, f2436_state_r9_0_1_0_1_2_1_4, f2436_state_r9_0_1_0_1_2_1_5] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_1 : cutEval 4 f2436_state_r9_0_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_2_1]
  simp [f2436_done_r9_0_1_0_1_2_1_0, f2436_done_r9_0_1_0_1_2_1_1, f2436_done_r9_0_1_0_1_2_1_2, f2436_done_r9_0_1_0_1_2_1_3, f2436_done_r9_0_1_0_1_2_1_4, f2436_done_r9_0_1_0_1_2_1_5]
def f2436_state_r9_0_1_0_1_2_2 : CutState := ⟨12,[9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r9_0_1_0_1_2_2 : frontier 4 1 f2436_state_r9_0_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2_2 : cutEval 4 f2436_state_r9_0_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_2_2]
  rfl
def f2436_state_r9_0_1_0_1_2 : CutState := ⟨13,[9224,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r9_0_1_0_1_2 : frontier 4 1 f2436_state_r9_0_1_0_1_2 = [f2436_state_r9_0_1_0_1_2_0, f2436_state_r9_0_1_0_1_2_1, f2436_state_r9_0_1_0_1_2_2] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_2 : cutEval 4 f2436_state_r9_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_2]
  simp [f2436_done_r9_0_1_0_1_2_0, f2436_done_r9_0_1_0_1_2_1, f2436_done_r9_0_1_0_1_2_2]
end ShanDenseSearch
