import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block16
import F2436Rep3Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_0_2_4_1_2 : CutState := ⟨11,[10244,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[148,276,4116]),(false,[548,1060]),(false,[196,4164]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_2_4_1_2 : frontier 4 4 f2436_state_r3_0_2_0_2_4_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_1_2 : cutEval 4 f2436_state_r3_0_2_0_2_4_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_0_2_4_1_2]
  rfl
def f2436_state_r3_0_2_0_2_4_1 : CutState := ⟨12,[10244,6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[274,2066]),(false,[8226]),(false,[2114]),(false,[140,524,1036,4108]),(false,[148,276,4116]),(false,[548,1060]),(false,[196,4164]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_0_2_4_1 : frontier 4 1 f2436_state_r3_0_2_0_2_4_1 = [f2436_state_r3_0_2_0_2_4_1_0, f2436_state_r3_0_2_0_2_4_1_1, f2436_state_r3_0_2_0_2_4_1_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_1 : cutEval 4 f2436_state_r3_0_2_0_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_4_1]
  simp [f2436_done_r3_0_2_0_2_4_1_0, f2436_done_r3_0_2_0_2_4_1_1, f2436_done_r3_0_2_0_2_4_1_2]
def f2436_state_r3_0_2_0_2_4_2 : CutState := ⟨12,[6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[336,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_0_2_4_2 : frontier 4 1 f2436_state_r3_0_2_0_2_4_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4_2 : cutEval 4 f2436_state_r3_0_2_0_2_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_4_2]
  rfl
def f2436_state_r3_0_2_0_2_4 : CutState := ⟨13,[6176,8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[336,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_0_2_4 : frontier 4 1 f2436_state_r3_0_2_0_2_4 = [f2436_state_r3_0_2_0_2_4_0, f2436_state_r3_0_2_0_2_4_1, f2436_state_r3_0_2_0_2_4_2] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_4 : cutEval 4 f2436_state_r3_0_2_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_4]
  simp [f2436_done_r3_0_2_0_2_4_0, f2436_done_r3_0_2_0_2_4_1, f2436_done_r3_0_2_0_2_4_2]
def f2436_state_r3_0_2_0_2_5 : CutState := ⟨13,[8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_0_2_5 : frontier 4 1 f2436_state_r3_0_2_0_2_5 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_2_5 : cutEval 4 f2436_state_r3_0_2_0_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2_5]
  rfl
def f2436_state_r3_0_2_0_2 : CutState := ⟨14,[8720,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_0_2 : frontier 4 1 f2436_state_r3_0_2_0_2 = [f2436_state_r3_0_2_0_2_0, f2436_state_r3_0_2_0_2_1, f2436_state_r3_0_2_0_2_2, f2436_state_r3_0_2_0_2_3, f2436_state_r3_0_2_0_2_4, f2436_state_r3_0_2_0_2_5] := by decide +kernel
theorem f2436_done_r3_0_2_0_2 : cutEval 4 f2436_state_r3_0_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_0_2]
  simp [f2436_done_r3_0_2_0_2_0, f2436_done_r3_0_2_0_2_1, f2436_done_r3_0_2_0_2_2, f2436_done_r3_0_2_0_2_3, f2436_done_r3_0_2_0_2_4, f2436_done_r3_0_2_0_2_5]
def f2436_state_r3_0_2_0_3_0 : CutState := ⟨13,[6146,8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[162,290,1058]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_3_0 : frontier 4 5 f2436_state_r3_0_2_0_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_3_0 : cutEval 4 f2436_state_r3_0_2_0_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_2_0_3_0]
  rfl
def f2436_state_r3_0_2_0_3_1 : CutState := ⟨13,[6148,8736,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[532,1044,8212]),(false,[164,292,1060]),(false,[196]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r3_0_2_0_3_1 : frontier 4 5 f2436_state_r3_0_2_0_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_0_3_1 : cutEval 4 f2436_state_r3_0_2_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_2_0_3_1]
  rfl
end ShanDenseSearch
