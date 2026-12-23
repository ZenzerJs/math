import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_1_1_1_1 : CutState := ⟨13,[6148,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[194,322,2114]),(false,[140,1036]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_1_1 : frontier 4 5 f2436_state_r3_0_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_1_1 : cutEval 4 f2436_state_r3_0_1_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_1_1_1_1]
  rfl
def f2436_state_r3_0_1_1_1_2 : CutState := ⟨13,[6160,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042]),(false,[290,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548]),(false,[]),(false,[208,592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_1_1_1_2 : frontier 4 2 f2436_state_r3_0_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_1_2 : cutEval 4 f2436_state_r3_0_1_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_1_2]
  rfl
def f2436_state_r3_0_1_1_1_3 : CutState := ⟨13,[6176,8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,266,1034,2058]),(false,[274,2066]),(false,[162,290,1058]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[548,1060]),(false,[]),(false,[208,592,2128,4176]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_0_1_1_1_3 : frontier 4 2 f2436_state_r3_0_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_1_3 : cutEval 4 f2436_state_r3_0_1_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_1_1_1_3]
  rfl
def f2436_state_r3_0_1_1_1_4 : CutState := ⟨13,[8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_1_1_1_4 : frontier 4 1 f2436_state_r3_0_1_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_1_4 : cutEval 4 f2436_state_r3_0_1_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_1_4]
  rfl
def f2436_state_r3_0_1_1_1 : CutState := ⟨14,[8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_1_1_1 : frontier 4 1 f2436_state_r3_0_1_1_1 = [f2436_state_r3_0_1_1_1_0, f2436_state_r3_0_1_1_1_1, f2436_state_r3_0_1_1_1_2, f2436_state_r3_0_1_1_1_3, f2436_state_r3_0_1_1_1_4] := by decide +kernel
theorem f2436_done_r3_0_1_1_1 : cutEval 4 f2436_state_r3_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_1]
  simp [f2436_done_r3_0_1_1_1_0, f2436_done_r3_0_1_1_1_1, f2436_done_r3_0_1_1_1_2, f2436_done_r3_0_1_1_1_3, f2436_done_r3_0_1_1_1_4]
def f2436_state_r3_0_1_1_2_0_0 : CutState := ⟨12,[10248,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034]),(false,[146,274,1042]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036]),(false,[148,2068,4116]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r3_0_1_1_2_0_0 : frontier 4 4 f2436_state_r3_0_1_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_0 : cutEval 4 f2436_state_r3_0_1_1_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_1_1_2_0_0]
  rfl
def f2436_state_r3_0_1_1_2_0_1_0 : CutState := ⟨11,[145,10272,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[545,1057,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[]),(false,[194,8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[196,2116,4164]),(false,[2128]),(false,[])],0,10⟩
theorem f2436_children_r3_0_1_1_2_0_1_0 : frontier 4 1 f2436_state_r3_0_1_1_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_1_0 : cutEval 4 f2436_state_r3_0_1_1_2_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_1_1_2_0_1_0]
  rfl
def f2436_state_r3_0_1_1_2_0_1_1 : CutState := ⟨11,[1041,10272,6146,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,266,1034,8202]),(false,[274]),(false,[1058]),(false,[8258]),(false,[140,1036,2060]),(false,[2068]),(false,[548]),(false,[2116]),(false,[2128]),(false,[1120])],0,10⟩
theorem f2436_children_r3_0_1_1_2_0_1_1 : frontier 4 4 f2436_state_r3_0_1_1_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_1_1_2_0_1_1 : cutEval 4 f2436_state_r3_0_1_1_2_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_1_1_2_0_1_1]
  rfl
end ShanDenseSearch
