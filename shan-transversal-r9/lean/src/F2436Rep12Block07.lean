import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_1_0_1_2_1 : CutState := ⟨11,[1041,10272,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,1034]),(false,[2066]),(false,[546]),(false,[2114]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,1060,4132]),(false,[196]),(false,[336,2128]),(false,[])],0,10⟩
theorem f2436_children_r12_0_2_1_0_1_2_1 : frontier 4 4 f2436_state_r12_0_2_1_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_2_1 : cutEval 4 f2436_state_r12_0_2_1_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_2_1]
  rfl
def f2436_state_r12_0_2_1_0_1_2_2 : CutState := ⟨11,[8209,10272,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[522,1034]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276]),(false,[164,292,4132]),(false,[196,4164]),(false,[336,2128]),(false,[352])],0,10⟩
theorem f2436_children_r12_0_2_1_0_1_2_2 : frontier 4 4 f2436_state_r12_0_2_1_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_2_2 : cutEval 4 f2436_state_r12_0_2_1_0_1_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_2_2]
  rfl
def f2436_state_r12_0_2_1_0_1_2_3 : CutState := ⟨11,[10272,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522,1034]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_1_0_1_2_3 : frontier 4 4 f2436_state_r12_0_2_1_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_2_3 : cutEval 4 f2436_state_r12_0_2_1_0_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_0_1_2_3]
  rfl
def f2436_state_r12_0_2_1_0_1_2 : CutState := ⟨12,[10272,6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034]),(false,[2066]),(false,[546,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,1060,4132]),(false,[196,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r12_0_2_1_0_1_2 : frontier 4 1 f2436_state_r12_0_2_1_0_1_2 = [f2436_state_r12_0_2_1_0_1_2_0, f2436_state_r12_0_2_1_0_1_2_1, f2436_state_r12_0_2_1_0_1_2_2, f2436_state_r12_0_2_1_0_1_2_3] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_2 : cutEval 4 f2436_state_r12_0_2_1_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0_1_2]
  simp [f2436_done_r12_0_2_1_0_1_2_0, f2436_done_r12_0_2_1_0_1_2_1, f2436_done_r12_0_2_1_0_1_2_2, f2436_done_r12_0_2_1_0_1_2_3]
def f2436_state_r12_0_2_1_0_1_3 : CutState := ⟨12,[6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_0_2_1_0_1_3 : frontier 4 1 f2436_state_r12_0_2_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1_3 : cutEval 4 f2436_state_r12_0_2_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0_1_3]
  rfl
def f2436_state_r12_0_2_1_0_1 : CutState := ⟨13,[6152,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r12_0_2_1_0_1 : frontier 4 1 f2436_state_r12_0_2_1_0_1 = [f2436_state_r12_0_2_1_0_1_0, f2436_state_r12_0_2_1_0_1_1, f2436_state_r12_0_2_1_0_1_2, f2436_state_r12_0_2_1_0_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_1 : cutEval 4 f2436_state_r12_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0_1]
  simp [f2436_done_r12_0_2_1_0_1_0, f2436_done_r12_0_2_1_0_1_1, f2436_done_r12_0_2_1_0_1_2, f2436_done_r12_0_2_1_0_1_3]
def f2436_state_r12_0_2_1_0_2 : CutState := ⟨13,[6160,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,4132]),(false,[196,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r12_0_2_1_0_2 : frontier 4 5 f2436_state_r12_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_2 : cutEval 4 f2436_state_r12_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_1_0_2]
  rfl
def f2436_state_r12_0_2_1_0_3 : CutState := ⟨13,[6176,4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,4116]),(false,[164,292,1060,8228]),(false,[196,4164]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r12_0_2_1_0_3 : frontier 4 5 f2436_state_r12_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_3 : cutEval 4 f2436_state_r12_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_1_0_3]
  rfl
end ShanDenseSearch
