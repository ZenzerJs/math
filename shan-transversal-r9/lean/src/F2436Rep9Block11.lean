import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_1_0_1_3_0 : CutState := ⟨12,[10248,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,1036]),(false,[532,2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r9_0_1_0_1_3_0 : frontier 4 4 f2436_state_r9_0_1_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_0 : cutEval 4 f2436_state_r9_0_1_0_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_0_1_0_1_3_0]
  rfl
def f2436_state_r9_0_1_0_1_3_1_0 : CutState := ⟨11,[145,10272,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[290]),(false,[8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[608])],0,10⟩
theorem f2436_children_r9_0_1_0_1_3_1_0 : frontier 4 3 f2436_state_r9_0_1_0_1_3_1_0 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_1_0 : cutEval 4 f2436_state_r9_0_1_0_1_3_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_3_1_0]
  rfl
def f2436_state_r9_0_1_0_1_3_1_1 : CutState := ⟨11,[529,10272,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[266,1034,8202]),(false,[274]),(false,[290,1058]),(false,[322,8258]),(false,[1036,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[1120])],0,10⟩
theorem f2436_children_r9_0_1_0_1_3_1_1 : frontier 4 2 f2436_state_r9_0_1_0_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_1_1 : cutEval 4 f2436_state_r9_0_1_0_1_3_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_0_1_3_1_1]
  rfl
def f2436_state_r9_0_1_0_1_3_1_2 : CutState := ⟨11,[4113,10272,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,8202]),(false,[274]),(false,[290,1058]),(false,[322,8258]),(false,[140,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r9_0_1_0_1_3_1_2 : frontier 4 2 f2436_state_r9_0_1_0_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_1_2 : cutEval 4 f2436_state_r9_0_1_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_0_1_0_1_3_1_2]
  rfl
def f2436_state_r9_0_1_0_1_3_1_3 : CutState := ⟨11,[10272,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[290,1058]),(false,[322,8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r9_0_1_0_1_3_1_3 : frontier 4 3 f2436_state_r9_0_1_0_1_3_1_3 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_1_3 : cutEval 4 f2436_state_r9_0_1_0_1_3_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_1_0_1_3_1_3]
  rfl
def f2436_state_r9_0_1_0_1_3_1 : CutState := ⟨12,[10272,9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[290,1058]),(false,[322,8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r9_0_1_0_1_3_1 : frontier 4 1 f2436_state_r9_0_1_0_1_3_1 = [f2436_state_r9_0_1_0_1_3_1_0, f2436_state_r9_0_1_0_1_3_1_1, f2436_state_r9_0_1_0_1_3_1_2, f2436_state_r9_0_1_0_1_3_1_3] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_1 : cutEval 4 f2436_state_r9_0_1_0_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_3_1]
  simp [f2436_done_r9_0_1_0_1_3_1_0, f2436_done_r9_0_1_0_1_3_1_1, f2436_done_r9_0_1_0_1_3_1_2, f2436_done_r9_0_1_0_1_3_1_3]
def f2436_state_r9_0_1_0_1_3_2 : CutState := ⟨12,[9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532,2068]),(false,[548]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_0_1_0_1_3_2 : frontier 4 1 f2436_state_r9_0_1_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3_2 : cutEval 4 f2436_state_r9_0_1_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_3_2]
  rfl
def f2436_state_r9_0_1_0_1_3 : CutState := ⟨13,[9232,4616,2562,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274]),(false,[290,1058,8226]),(false,[322,8258]),(false,[140,1036,2060]),(false,[532,2068]),(false,[548]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r9_0_1_0_1_3 : frontier 4 1 f2436_state_r9_0_1_0_1_3 = [f2436_state_r9_0_1_0_1_3_0, f2436_state_r9_0_1_0_1_3_1, f2436_state_r9_0_1_0_1_3_2] := by decide +kernel
theorem f2436_done_r9_0_1_0_1_3 : cutEval 4 f2436_state_r9_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_1_0_1_3]
  simp [f2436_done_r9_0_1_0_1_3_0, f2436_done_r9_0_1_0_1_3_1, f2436_done_r9_0_1_0_1_3_2]
end ShanDenseSearch
