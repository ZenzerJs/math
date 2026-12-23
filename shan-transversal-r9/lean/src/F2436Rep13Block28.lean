import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block27
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_4_0 : CutState := ⟨15,[2562,8480,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,8210]),(false,[162,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r13_0_4_0 : frontier 4 1 f2436_state_r13_0_4_0 = [f2436_state_r13_0_4_0_0, f2436_state_r13_0_4_0_1, f2436_state_r13_0_4_0_2] := by decide +kernel
theorem f2436_done_r13_0_4_0 : cutEval 4 f2436_state_r13_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_0]
  simp [f2436_done_r13_0_4_0_0, f2436_done_r13_0_4_0_1, f2436_done_r13_0_4_0_2]
def f2436_state_r13_0_4_1_0_0 : CutState := ⟨13,[9217,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145]),(false,[161]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r13_0_4_1_0_0 : frontier 4 3 f2436_state_r13_0_4_1_0_0 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_0 : cutEval 4 f2436_state_r13_0_4_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_4_1_0_0]
  rfl
def f2436_state_r13_0_4_1_0_1 : CutState := ⟨13,[9218,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,2082]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r13_0_4_1_0_1 : frontier 4 5 f2436_state_r13_0_4_1_0_1 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_1 : cutEval 4 f2436_state_r13_0_4_1_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_4_1_0_1]
  rfl
def f2436_state_r13_0_4_1_0_2 : CutState := ⟨13,[9220,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r13_0_4_1_0_2 : frontier 4 1 f2436_state_r13_0_4_1_0_2 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_2 : cutEval 4 f2436_state_r13_0_4_1_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_1_0_2]
  rfl
def f2436_state_r13_0_4_1_0_3 : CutState := ⟨13,[9224,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,4108]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r13_0_4_1_0_3 : frontier 4 5 f2436_state_r13_0_4_1_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_3 : cutEval 4 f2436_state_r13_0_4_1_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_0_4_1_0_3]
  rfl
def f2436_state_r13_0_4_1_0_4 : CutState := ⟨13,[9232,4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276]),(false,[164,1060]),(false,[196,4164]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r13_0_4_1_0_4 : frontier 4 2 f2436_state_r13_0_4_1_0_4 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_4 : cutEval 4 f2436_state_r13_0_4_1_0_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_0_4_1_0_4]
  rfl
def f2436_state_r13_0_4_1_0_5 : CutState := ⟨13,[4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r13_0_4_1_0_5 : frontier 4 1 f2436_state_r13_0_4_1_0_5 = [] := by decide +kernel
theorem f2436_done_r13_0_4_1_0_5 : cutEval 4 f2436_state_r13_0_4_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_1_0_5]
  rfl
def f2436_state_r13_0_4_1_0 : CutState := ⟨14,[4609,2564,8480,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[6146,6152,6160,6176]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[2066]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,1044,8212]),(false,[164,1060,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r13_0_4_1_0 : frontier 4 1 f2436_state_r13_0_4_1_0 = [f2436_state_r13_0_4_1_0_0, f2436_state_r13_0_4_1_0_1, f2436_state_r13_0_4_1_0_2, f2436_state_r13_0_4_1_0_3, f2436_state_r13_0_4_1_0_4, f2436_state_r13_0_4_1_0_5] := by decide +kernel
theorem f2436_done_r13_0_4_1_0 : cutEval 4 f2436_state_r13_0_4_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_4_1_0]
  simp [f2436_done_r13_0_4_1_0_0, f2436_done_r13_0_4_1_0_1, f2436_done_r13_0_4_1_0_2, f2436_done_r13_0_4_1_0_3, f2436_done_r13_0_4_1_0_4, f2436_done_r13_0_4_1_0_5]
end ShanDenseSearch
