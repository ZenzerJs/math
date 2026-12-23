import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block50
import F2436Rep3Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_4_0_0 : CutState := ⟨14,[8706,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[146,274,1042,2066]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[548,1060]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_4_0_0 : frontier 4 1 f2436_state_r3_0_4_0_0 = [f2436_state_r3_0_4_0_0_0, f2436_state_r3_0_4_0_0_1, f2436_state_r3_0_4_0_0_2, f2436_state_r3_0_4_0_0_3, f2436_state_r3_0_4_0_0_4, f2436_state_r3_0_4_0_0_5] := by decide +kernel
theorem f2436_done_r3_0_4_0_0 : cutEval 4 f2436_state_r3_0_4_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_0]
  simp [f2436_done_r3_0_4_0_0_0, f2436_done_r3_0_4_0_0_1, f2436_done_r3_0_4_0_0_2, f2436_done_r3_0_4_0_0_3, f2436_done_r3_0_4_0_0_4, f2436_done_r3_0_4_0_0_5]
def f2436_state_r3_0_4_0_1_0 : CutState := ⟨13,[6146,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[276,2068]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_1_0 : frontier 4 5 f2436_state_r3_0_4_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_0 : cutEval 4 f2436_state_r3_0_4_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_4_0_1_0]
  rfl
def f2436_state_r3_0_4_0_1_1 : CutState := ⟨13,[6148,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546]),(false,[]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[164,1060]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_1_1 : frontier 4 1 f2436_state_r3_0_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_1 : cutEval 4 f2436_state_r3_0_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1_1]
  rfl
def f2436_state_r3_0_4_0_1_2 : CutState := ⟨13,[6152,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_1_2 : frontier 4 5 f2436_state_r3_0_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_2 : cutEval 4 f2436_state_r3_0_4_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_4_0_1_2]
  rfl
def f2436_state_r3_0_4_0_1_3_0 : CutState := ⟨12,[10242,6160,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,4106]),(false,[1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[276]),(false,[2084]),(false,[2116]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],0,11⟩
theorem f2436_children_r3_0_4_0_1_3_0 : frontier 4 4 f2436_state_r3_0_4_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_3_0 : cutEval 4 f2436_state_r3_0_4_0_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_4_0_1_3_0]
  rfl
def f2436_state_r3_0_4_0_1_3_1 : CutState := ⟨12,[10248,6160,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,4106]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_4_0_1_3_1 : frontier 4 4 f2436_state_r3_0_4_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_3_1 : cutEval 4 f2436_state_r3_0_4_0_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_4_0_1_3_1]
  rfl
def f2436_state_r3_0_4_0_1_3_2 : CutState := ⟨12,[6160,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_1_3_2 : frontier 4 1 f2436_state_r3_0_4_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_3_2 : cutEval 4 f2436_state_r3_0_4_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1_3_2]
  rfl
def f2436_state_r3_0_4_0_1_3 : CutState := ⟨13,[6160,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_4_0_1_3 : frontier 4 1 f2436_state_r3_0_4_0_1_3 = [f2436_state_r3_0_4_0_1_3_0, f2436_state_r3_0_4_0_1_3_1, f2436_state_r3_0_4_0_1_3_2] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_3 : cutEval 4 f2436_state_r3_0_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1_3]
  simp [f2436_done_r3_0_4_0_1_3_0, f2436_done_r3_0_4_0_1_3_1, f2436_done_r3_0_4_0_1_3_2]
end ShanDenseSearch
