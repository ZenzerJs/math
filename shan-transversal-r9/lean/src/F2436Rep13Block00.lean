import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_0_0 : CutState := ⟨15,[2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[4616]),(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r13_0_0_0 : frontier 4 4 f2436_state_r13_0_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_0_0 : cutEval 4 f2436_state_r13_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_0_0]
  rfl
def f2436_state_r13_0_0_1_0 : CutState := ⟨14,[4610,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,268,1036,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r13_0_0_1_0 : frontier 4 4 f2436_state_r13_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_0 : cutEval 4 f2436_state_r13_0_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_0_1_0]
  rfl
def f2436_state_r13_0_0_1_1_0 : CutState := ⟨13,[9217,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160,6176]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r13_0_0_1_1_0 : frontier 4 5 f2436_state_r13_0_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_0 : cutEval 4 f2436_state_r13_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_0_1_1_0]
  rfl
def f2436_state_r13_0_0_1_1_1 : CutState := ⟨13,[9220,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140,268]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r13_0_0_1_1_1 : frontier 4 1 f2436_state_r13_0_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_1 : cutEval 4 f2436_state_r13_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_1_1_1]
  rfl
def f2436_state_r13_0_0_1_1_2 : CutState := ⟨13,[9224,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r13_0_0_1_1_2 : frontier 4 4 f2436_state_r13_0_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_2 : cutEval 4 f2436_state_r13_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_0_1_1_2]
  rfl
def f2436_state_r13_0_0_1_1_3 : CutState := ⟨13,[9232,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276]),(false,[292,1060,8228]),(false,[324,8260]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r13_0_0_1_1_3 : frontier 4 2 f2436_state_r13_0_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_3 : cutEval 4 f2436_state_r13_0_0_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_0_1_1_3]
  rfl
def f2436_state_r13_0_0_1_1_4 : CutState := ⟨13,[9248,4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,1034,2058]),(false,[530]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[276,1044,8212]),(false,[164,292]),(false,[324,8260]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r13_0_0_1_1_4 : frontier 4 2 f2436_state_r13_0_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_4 : cutEval 4 f2436_state_r13_0_0_1_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_0_1_1_4]
  rfl
def f2436_state_r13_0_0_1_1_5 : CutState := ⟨13,[4616,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[196,324,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r13_0_0_1_1_5 : frontier 4 1 f2436_state_r13_0_0_1_1_5 = [] := by decide +kernel
theorem f2436_done_r13_0_0_1_1_5 : cutEval 4 f2436_state_r13_0_0_1_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_0_1_1_5]
  rfl
end ShanDenseSearch
