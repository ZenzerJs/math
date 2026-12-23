import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block22
import F2436Rep2Block23
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_4_0_3_2_1_3 : CutState := ⟨11,[10244,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,266,522]),(false,[274,2066,8210]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[148,276,1044]),(false,[164,548,1060,4132]),(false,[196,4164]),(false,[336]),(false,[224])],0,11⟩
theorem f2436_children_r2_0_4_0_3_2_1_3 : frontier 4 3 f2436_state_r2_0_4_0_3_2_1_3 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_1_3 : cutEval 4 f2436_state_r2_0_4_0_3_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_4_0_3_2_1_3]
  rfl
def f2436_state_r2_0_4_0_3_2_1 : CutState := ⟨12,[10244,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[274,2066,8210]),(false,[2082]),(false,[2114]),(false,[140,268,524]),(false,[148,276,1044]),(false,[164,548,1060,4132]),(false,[196,4164]),(false,[336]),(false,[224])],0,11⟩
theorem f2436_children_r2_0_4_0_3_2_1 : frontier 4 1 f2436_state_r2_0_4_0_3_2_1 = [f2436_state_r2_0_4_0_3_2_1_0, f2436_state_r2_0_4_0_3_2_1_1, f2436_state_r2_0_4_0_3_2_1_2, f2436_state_r2_0_4_0_3_2_1_3] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_1 : cutEval 4 f2436_state_r2_0_4_0_3_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3_2_1]
  simp [f2436_done_r2_0_4_0_3_2_1_0, f2436_done_r2_0_4_0_3_2_1_1, f2436_done_r2_0_4_0_3_2_1_2, f2436_done_r2_0_4_0_3_2_1_3]
def f2436_state_r2_0_4_0_3_2_2 : CutState := ⟨12,[10256,6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[2082]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044]),(false,[2084]),(false,[196,2116,4164]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r2_0_4_0_3_2_2 : frontier 4 4 f2436_state_r2_0_4_0_3_2_2 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_2 : cutEval 4 f2436_state_r2_0_4_0_3_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_4_0_3_2_2]
  rfl
def f2436_state_r2_0_4_0_3_2_3 : CutState := ⟨12,[6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[336]),(false,[224])],1,11⟩
theorem f2436_children_r2_0_4_0_3_2_3 : frontier 4 1 f2436_state_r2_0_4_0_3_2_3 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2_3 : cutEval 4 f2436_state_r2_0_4_0_3_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3_2_3]
  rfl
def f2436_state_r2_0_4_0_3_2 : CutState := ⟨13,[6152,9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[336]),(false,[224])],1,11⟩
theorem f2436_children_r2_0_4_0_3_2 : frontier 4 1 f2436_state_r2_0_4_0_3_2 = [f2436_state_r2_0_4_0_3_2_0, f2436_state_r2_0_4_0_3_2_1, f2436_state_r2_0_4_0_3_2_2, f2436_state_r2_0_4_0_3_2_3] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_2 : cutEval 4 f2436_state_r2_0_4_0_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3_2]
  simp [f2436_done_r2_0_4_0_3_2_0, f2436_done_r2_0_4_0_3_2_1, f2436_done_r2_0_4_0_3_2_2, f2436_done_r2_0_4_0_3_2_3]
def f2436_state_r2_0_4_0_3_3 : CutState := ⟨13,[9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_0_4_0_3_3 : frontier 4 1 f2436_state_r2_0_4_0_3_3 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_3_3 : cutEval 4 f2436_state_r2_0_4_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3_3]
  rfl
def f2436_state_r2_0_4_0_3 : CutState := ⟨14,[9224,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066,8210]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,548,1060,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_0_4_0_3 : frontier 4 1 f2436_state_r2_0_4_0_3 = [f2436_state_r2_0_4_0_3_0, f2436_state_r2_0_4_0_3_1, f2436_state_r2_0_4_0_3_2, f2436_state_r2_0_4_0_3_3] := by decide +kernel
theorem f2436_done_r2_0_4_0_3 : cutEval 4 f2436_state_r2_0_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_4_0_3]
  simp [f2436_done_r2_0_4_0_3_0, f2436_done_r2_0_4_0_3_1, f2436_done_r2_0_4_0_3_2, f2436_done_r2_0_4_0_3_3]
def f2436_state_r2_0_4_0_4 : CutState := ⟨14,[9232,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244,10248]),(false,[145]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066]),(false,[162,546,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[164,548,1060]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,608,1120])],2,11⟩
theorem f2436_children_r2_0_4_0_4 : frontier 4 6 f2436_state_r2_0_4_0_4 = [] := by decide +kernel
theorem f2436_done_r2_0_4_0_4 : cutEval 4 f2436_state_r2_0_4_0_4 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_0_4_0_4]
  rfl
end ShanDenseSearch
