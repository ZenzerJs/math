import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_2_1_0_1_0_5 : CutState := ⟨11,[6152,9218,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057,2081,8225]),(false,[138,522]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r13_1_2_1_0_1_0_5 : frontier 4 1 f2436_state_r13_1_2_1_0_1_0_5 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_1_0_5 : cutEval 4 f2436_state_r13_1_2_1_0_1_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0_1_0_5]
  rfl
def f2436_state_r13_1_2_1_0_1_0 : CutState := ⟨12,[6152,9218,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r13_1_2_1_0_1_0 : frontier 4 1 f2436_state_r13_1_2_1_0_1_0 = [f2436_state_r13_1_2_1_0_1_0_0, f2436_state_r13_1_2_1_0_1_0_1, f2436_state_r13_1_2_1_0_1_0_2, f2436_state_r13_1_2_1_0_1_0_3, f2436_state_r13_1_2_1_0_1_0_4, f2436_state_r13_1_2_1_0_1_0_5] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_1_0 : cutEval 4 f2436_state_r13_1_2_1_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0_1_0]
  simp [f2436_done_r13_1_2_1_0_1_0_0, f2436_done_r13_1_2_1_0_1_0_1, f2436_done_r13_1_2_1_0_1_0_2, f2436_done_r13_1_2_1_0_1_0_3, f2436_done_r13_1_2_1_0_1_0_4, f2436_done_r13_1_2_1_0_1_0_5]
def f2436_state_r13_1_2_1_0_1_1 : CutState := ⟨12,[9218,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_1_2_1_0_1_1 : frontier 4 1 f2436_state_r13_1_2_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_1_1 : cutEval 4 f2436_state_r13_1_2_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0_1_1]
  rfl
def f2436_state_r13_1_2_1_0_1 : CutState := ⟨13,[9218,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_1_2_1_0_1 : frontier 4 1 f2436_state_r13_1_2_1_0_1 = [f2436_state_r13_1_2_1_0_1_0, f2436_state_r13_1_2_1_0_1_1] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_1 : cutEval 4 f2436_state_r13_1_2_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0_1]
  simp [f2436_done_r13_1_2_1_0_1_0, f2436_done_r13_1_2_1_0_1_1]
def f2436_state_r13_1_2_1_0_2 : CutState := ⟨13,[9232,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546]),(false,[578,4162]),(false,[1036,4108]),(false,[148,276,4116]),(false,[292,8228]),(false,[4164]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r13_1_2_1_0_2 : frontier 4 4 f2436_state_r13_1_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_2 : cutEval 4 f2436_state_r13_1_2_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_1_2_1_0_2]
  rfl
def f2436_state_r13_1_2_1_0_3 : CutState := ⟨13,[9248,4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,4130]),(false,[578,4162]),(false,[1036,4108]),(false,[276,8212]),(false,[164,292,4132]),(false,[4164]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r13_1_2_1_0_3 : frontier 4 3 f2436_state_r13_1_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_3 : cutEval 4 f2436_state_r13_1_2_1_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_1_0_3]
  rfl
def f2436_state_r13_1_2_1_0_4 : CutState := ⟨13,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_1_2_1_0_4 : frontier 4 1 f2436_state_r13_1_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_0_4 : cutEval 4 f2436_state_r13_1_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0_4]
  rfl
def f2436_state_r13_1_2_1_0 : CutState := ⟨14,[4609,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r13_1_2_1_0 : frontier 4 1 f2436_state_r13_1_2_1_0 = [f2436_state_r13_1_2_1_0_0, f2436_state_r13_1_2_1_0_1, f2436_state_r13_1_2_1_0_2, f2436_state_r13_1_2_1_0_3, f2436_state_r13_1_2_1_0_4] := by decide +kernel
theorem f2436_done_r13_1_2_1_0 : cutEval 4 f2436_state_r13_1_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_0]
  simp [f2436_done_r13_1_2_1_0_0, f2436_done_r13_1_2_1_0_1, f2436_done_r13_1_2_1_0_2, f2436_done_r13_1_2_1_0_3, f2436_done_r13_1_2_1_0_4]
end ShanDenseSearch
