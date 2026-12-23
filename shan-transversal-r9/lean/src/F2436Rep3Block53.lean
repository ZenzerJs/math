import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block52
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_4_0_1_4 : CutState := ⟨13,[6176,8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,1060]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_0_4_0_1_4 : frontier 4 1 f2436_state_r3_0_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_4 : cutEval 4 f2436_state_r3_0_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1_4]
  rfl
def f2436_state_r3_0_4_0_1_5 : CutState := ⟨13,[8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_4_0_1_5 : frontier 4 1 f2436_state_r3_0_4_0_1_5 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_1_5 : cutEval 4 f2436_state_r3_0_4_0_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1_5]
  rfl
def f2436_state_r3_0_4_0_1 : CutState := ⟨14,[8708,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,276,1044,2068]),(false,[164,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_4_0_1 : frontier 4 1 f2436_state_r3_0_4_0_1 = [f2436_state_r3_0_4_0_1_0, f2436_state_r3_0_4_0_1_1, f2436_state_r3_0_4_0_1_2, f2436_state_r3_0_4_0_1_3, f2436_state_r3_0_4_0_1_4, f2436_state_r3_0_4_0_1_5] := by decide +kernel
theorem f2436_done_r3_0_4_0_1 : cutEval 4 f2436_state_r3_0_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_1]
  simp [f2436_done_r3_0_4_0_1_0, f2436_done_r3_0_4_0_1_1, f2436_done_r3_0_4_0_1_2, f2436_done_r3_0_4_0_1_3, f2436_done_r3_0_4_0_1_4, f2436_done_r3_0_4_0_1_5]
def f2436_state_r3_0_4_0_2_0 : CutState := ⟨13,[6146,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034]),(false,[146,274,1042,8210]),(false,[162,546,1058]),(false,[194]),(false,[140,268,1036,2060,4108]),(false,[276,2068]),(false,[164,548,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_4_0_2_0 : frontier 4 2 f2436_state_r3_0_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_2_0 : cutEval 4 f2436_state_r3_0_4_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_4_0_2_0]
  rfl
def f2436_state_r3_0_4_0_2_1 : CutState := ⟨13,[6148,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,2058,4106]),(false,[274,2066]),(false,[162,546,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,548,1060]),(false,[196]),(false,[1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r3_0_4_0_2_1 : frontier 4 2 f2436_state_r3_0_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_2_1 : cutEval 4 f2436_state_r3_0_4_0_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_4_0_2_1]
  rfl
def f2436_state_r3_0_4_0_2_2 : CutState := ⟨13,[6152,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[608])],1,11⟩
theorem f2436_children_r3_0_4_0_2_2 : frontier 4 5 f2436_state_r3_0_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_2_2 : cutEval 4 f2436_state_r3_0_4_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_4_0_2_2]
  rfl
def f2436_state_r3_0_4_0_2_3_0_0 : CutState := ⟨11,[145,10242,6160,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[1057]),(false,[138,266,1034,4106]),(false,[274,1042]),(false,[162,546,4130]),(false,[194,4162]),(false,[140,268,1036,2060,4108]),(false,[276,8212]),(false,[]),(false,[]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r3_0_4_0_2_3_0_0 : frontier 4 1 f2436_state_r3_0_4_0_2_3_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_2_3_0_0 : cutEval 4 f2436_state_r3_0_4_0_2_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_4_0_2_3_0_0]
  rfl
def f2436_state_r3_0_4_0_2_3_0_1 : CutState := ⟨11,[1041,10242,6160,8712,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,266,1034,4106]),(false,[146,274]),(false,[162,546,4130]),(false,[194,4162]),(false,[140,268,1036,2060]),(false,[276,8212]),(false,[2084]),(false,[2116]),(false,[8272]),(false,[608])],0,10⟩
theorem f2436_children_r3_0_4_0_2_3_0_1 : frontier 4 4 f2436_state_r3_0_4_0_2_3_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_4_0_2_3_0_1 : cutEval 4 f2436_state_r3_0_4_0_2_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_4_0_2_3_0_1]
  rfl
end ShanDenseSearch
