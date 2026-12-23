import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block21
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_4_0_1_2 : CutState := ⟨13,[9218,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_1_2 : frontier 4 1 f2436_state_r2_0_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_1_2 : cutEval 4 f2436_state_r2_0_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_1_2]
  rfl
def f2436_state_r2_0_4_0_1 : CutState := ⟨14,[9218,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_1 : frontier 4 1 f2436_state_r2_0_4_0_1 = [f2436_state_r2_0_4_0_1_0, f2436_state_r2_0_4_0_1_1, f2436_state_r2_0_4_0_1_2] := by decide +kernel
theorem f2436_done_r2_0_4_0_1 : cutEval 4 f2436_state_r2_0_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_1]
  simp [f2436_done_r2_0_4_0_1_0, f2436_done_r2_0_4_0_1_1, f2436_done_r2_0_4_0_1_2]
def f2436_state_r2_0_4_0_2_0 : CutState := ⟨13,[6148,9220,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[274]),(false,[162]),(false,[]),(false,[140,268,524]),(false,[148,276]),(false,[164,548]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_2_0 : frontier 4 5 f2436_state_r2_0_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_2_0 : cutEval 4 f2436_state_r2_0_4_0_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_0_2_0]
  rfl
def f2436_state_r2_0_4_0_2_1 : CutState := ⟨13,[6152,9220,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,8202]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[]),(false,[140,268,524]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r2_0_4_0_2_1 : frontier 4 5 f2436_state_r2_0_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_2_1 : cutEval 4 f2436_state_r2_0_4_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_4_0_2_1]
  rfl
def f2436_state_r2_0_4_0_2_2 : CutState := ⟨13,[9220,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_2_2 : frontier 4 1 f2436_state_r2_0_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_2_2 : cutEval 4 f2436_state_r2_0_4_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_2_2]
  rfl
def f2436_state_r2_0_4_0_2 : CutState := ⟨14,[9220,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r2_0_4_0_2 : frontier 4 1 f2436_state_r2_0_4_0_2 = [f2436_state_r2_0_4_0_2_0, f2436_state_r2_0_4_0_2_1, f2436_state_r2_0_4_0_2_2] := by decide +kernel
theorem f2436_done_r2_0_4_0_2 : cutEval 4 f2436_state_r2_0_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_2]
  simp [f2436_done_r2_0_4_0_2_0, f2436_done_r2_0_4_0_2_1, f2436_done_r2_0_4_0_2_2]
def f2436_state_r2_0_4_0_3_0 : CutState := ⟨13,[6146,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[194]),(false,[140,268,524,2060,4108]),(false,[276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r2_0_4_0_3_0 : frontier 4 2 f2436_state_r2_0_4_0_3_0 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_0 : cutEval 4 f2436_state_r2_0_4_0_3_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_4_0_3_0]
  rfl
def f2436_state_r2_0_4_0_3_1 : CutState := ⟨13,[6148,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[196]),(false,[208,336,1104,8272]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r2_0_4_0_3_1 : frontier 4 2 f2436_state_r2_0_4_0_3_1 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_1 : cutEval 4 f2436_state_r2_0_4_0_3_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_4_0_3_1]
  rfl
end ShanDenseSearch
