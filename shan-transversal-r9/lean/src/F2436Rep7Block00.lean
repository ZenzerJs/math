import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_0_0_0_0 : CutState := ⟨14,[8705,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[2084]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r7_0_0_0_0 : frontier 4 1 f2436_state_r7_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_0 : cutEval 4 f2436_state_r7_0_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_0_0]
  rfl
def f2436_state_r7_0_0_0_1 : CutState := ⟨14,[8708,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[1042]),(false,[1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r7_0_0_0_1 : frontier 4 5 f2436_state_r7_0_0_0_1 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_1 : cutEval 4 f2436_state_r7_0_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_0_1]
  rfl
def f2436_state_r7_0_0_0_2 : CutState := ⟨14,[8712,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[592,1104,8272]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_0_2 : frontier 4 5 f2436_state_r7_0_0_0_2 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_2 : cutEval 4 f2436_state_r7_0_0_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_0_2]
  rfl
def f2436_state_r7_0_0_0_3 : CutState := ⟨14,[8720,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9248]),(true,[6148,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[1058]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[2116]),(false,[208,336,1104,2128,4176]),(false,[608,1120,8288])],2,11⟩
theorem f2436_children_r7_0_0_0_3 : frontier 4 3 f2436_state_r7_0_0_0_3 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_3 : cutEval 4 f2436_state_r7_0_0_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_0_0_3]
  rfl
def f2436_state_r7_0_0_0_4 : CutState := ⟨14,[8736,2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,1034,4106]),(false,[1042]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[2116]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r7_0_0_0_4 : frontier 4 3 f2436_state_r7_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_4 : cutEval 4 f2436_state_r7_0_0_0_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_0_0_0_4]
  rfl
def f2436_state_r7_0_0_0_5 : CutState := ⟨14,[2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_0_0_0_5 : frontier 4 1 f2436_state_r7_0_0_0_5 = [] := by decide +kernel
theorem f2436_done_r7_0_0_0_5 : cutEval 4 f2436_state_r7_0_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_0_5]
  rfl
def f2436_state_r7_0_0_0 : CutState := ⟨15,[2562,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[2084]),(false,[2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r7_0_0_0 : frontier 4 1 f2436_state_r7_0_0_0 = [f2436_state_r7_0_0_0_0, f2436_state_r7_0_0_0_1, f2436_state_r7_0_0_0_2, f2436_state_r7_0_0_0_3, f2436_state_r7_0_0_0_4, f2436_state_r7_0_0_0_5] := by decide +kernel
theorem f2436_done_r7_0_0_0 : cutEval 4 f2436_state_r7_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_0_0_0]
  simp [f2436_done_r7_0_0_0_0, f2436_done_r7_0_0_0_1, f2436_done_r7_0_0_0_2, f2436_done_r7_0_0_0_3, f2436_done_r7_0_0_0_4, f2436_done_r7_0_0_0_5]
def f2436_state_r7_0_0_1_0 : CutState := ⟨14,[8705,2564,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9220,9224,9232,9248]),(true,[6146,6152,6160,6176]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r7_0_0_1_0 : frontier 4 5 f2436_state_r7_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r7_0_0_1_0 : cutEval 4 f2436_state_r7_0_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r7_0_0_1_0]
  rfl
end ShanDenseSearch
