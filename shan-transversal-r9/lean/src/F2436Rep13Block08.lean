import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_1_4_1_1 : CutState := ⟨13,[9218,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532]),(false,[1060]),(false,[]),(false,[592,2128,4176]),(false,[1120,4192])],1,11⟩
theorem f2436_children_r13_0_1_4_1_1 : frontier 4 2 f2436_state_r13_0_1_4_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_1 : cutEval 4 f2436_state_r13_0_1_4_1_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_1_4_1_1]
  rfl
def f2436_state_r13_0_1_4_1_2_0 : CutState := ⟨12,[6146,9224,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266]),(false,[]),(false,[162,290,1058,8226]),(false,[194,322,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[164,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r13_0_1_4_1_2_0 : frontier 4 3 f2436_state_r13_0_1_4_1_2_0 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_2_0 : cutEval 4 f2436_state_r13_0_1_4_1_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_1_4_1_2_0]
  rfl
def f2436_state_r13_0_1_4_1_2_1 : CutState := ⟨12,[6148,9224,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290]),(false,[194,322,2114]),(false,[140]),(false,[532]),(false,[164,1060]),(false,[196]),(false,[592]),(false,[224,1120])],0,11⟩
theorem f2436_children_r13_0_1_4_1_2_1 : frontier 4 5 f2436_state_r13_0_1_4_1_2_1 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_2_1 : cutEval 4 f2436_state_r13_0_1_4_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_1_4_1_2_1]
  rfl
def f2436_state_r13_0_1_4_1_2_2 : CutState := ⟨12,[9224,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r13_0_1_4_1_2_2 : frontier 4 1 f2436_state_r13_0_1_4_1_2_2 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_2_2 : cutEval 4 f2436_state_r13_0_1_4_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_1_4_1_2_2]
  rfl
def f2436_state_r13_0_1_4_1_2 : CutState := ⟨13,[9224,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,2058]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,2060]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592]),(false,[224,1120])],1,11⟩
theorem f2436_children_r13_0_1_4_1_2 : frontier 4 1 f2436_state_r13_0_1_4_1_2 = [f2436_state_r13_0_1_4_1_2_0, f2436_state_r13_0_1_4_1_2_1, f2436_state_r13_0_1_4_1_2_2] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_2 : cutEval 4 f2436_state_r13_0_1_4_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_1_4_1_2]
  simp [f2436_done_r13_0_1_4_1_2_0, f2436_done_r13_0_1_4_1_2_1, f2436_done_r13_0_1_4_1_2_2]
def f2436_state_r13_0_1_4_1_3 : CutState := ⟨13,[9232,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[290,1058,8226]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[532,2068]),(false,[1060]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[1120])],1,11⟩
theorem f2436_children_r13_0_1_4_1_3 : frontier 4 2 f2436_state_r13_0_1_4_1_3 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_3 : cutEval 4 f2436_state_r13_0_1_4_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_1_4_1_3]
  rfl
def f2436_state_r13_0_1_4_1_4 : CutState := ⟨13,[9248,4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,4113,8209]),(false,[161,4129]),(false,[138,266,1034,2058,8202]),(false,[]),(false,[162,290]),(false,[322,2114,8258]),(false,[140,1036,2060]),(false,[532]),(false,[164,4132]),(false,[2116,4164]),(false,[592]),(false,[224,4192])],1,11⟩
theorem f2436_children_r13_0_1_4_1_4 : frontier 4 1 f2436_state_r13_0_1_4_1_4 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_4 : cutEval 4 f2436_state_r13_0_1_4_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_1_4_1_4]
  rfl
def f2436_state_r13_0_1_4_1_5 : CutState := ⟨13,[4616,2592,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,1034,2058,8202]),(false,[2066]),(false,[162,290,1058,8226]),(false,[194,322,2114,8258]),(false,[140,1036,2060]),(false,[532,2068,4116]),(false,[164,1060,4132]),(false,[196,2116,4164]),(false,[592,2128,4176]),(false,[224,1120,4192])],2,11⟩
theorem f2436_children_r13_0_1_4_1_5 : frontier 4 1 f2436_state_r13_0_1_4_1_5 = [] := by decide +kernel
theorem f2436_done_r13_0_1_4_1_5 : cutEval 4 f2436_state_r13_0_1_4_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_1_4_1_5]
  rfl
end ShanDenseSearch
