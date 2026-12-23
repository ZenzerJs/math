import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_0_0_0 : CutState := ⟨13,[9217,8706,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_0_0_0 : frontier 4 6 f2436_state_r4_1_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_0_0 : cutEval 4 f2436_state_r4_1_2_0_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_1_2_0_0_0]
  rfl
def f2436_state_r4_1_2_0_0_1 : CutState := ⟨13,[9232,8706,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[524,1036,2060,4108]),(false,[]),(false,[8228]),(false,[]),(false,[208,336,2128]),(false,[352,1120,8288])],1,11⟩
theorem f2436_children_r4_1_2_0_0_1 : frontier 4 1 f2436_state_r4_1_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_0_1 : cutEval 4 f2436_state_r4_1_2_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_0_1]
  rfl
def f2436_state_r4_1_2_0_0_2 : CutState := ⟨13,[9248,8706,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,4130]),(false,[194,1090,4162]),(false,[524,1036,2060,4108]),(false,[8212]),(false,[]),(false,[]),(false,[336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r4_1_2_0_0_2 : frontier 4 1 f2436_state_r4_1_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_0_2 : cutEval 4 f2436_state_r4_1_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_0_2]
  rfl
def f2436_state_r4_1_2_0_0_3 : CutState := ⟨13,[8706,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_0_0_3 : frontier 4 1 f2436_state_r4_1_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_0_3 : cutEval 4 f2436_state_r4_1_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_0_3]
  rfl
def f2436_state_r4_1_2_0_0 : CutState := ⟨14,[8706,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9232,9248]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_0_0 : frontier 4 1 f2436_state_r4_1_2_0_0 = [f2436_state_r4_1_2_0_0_0, f2436_state_r4_1_2_0_0_1, f2436_state_r4_1_2_0_0_2, f2436_state_r4_1_2_0_0_3] := by decide +kernel
theorem f2436_done_r4_1_2_0_0 : cutEval 4 f2436_state_r4_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_0]
  simp [f2436_done_r4_1_2_0_0_0, f2436_done_r4_1_2_0_0_1, f2436_done_r4_1_2_0_0_2, f2436_done_r4_1_2_0_0_3]
def f2436_state_r4_1_2_0_1_0_0_0 : CutState := ⟨11,[145,6152,9217,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,2081]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,8226]),(false,[578]),(false,[140,1036]),(false,[276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[336,2128]),(false,[224])],0,10⟩
theorem f2436_children_r4_1_2_0_1_0_0_0 : frontier 4 4 f2436_state_r4_1_2_0_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_1_0_0_0 : cutEval 4 f2436_state_r4_1_2_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_2_0_1_0_0_0]
  rfl
def f2436_state_r4_1_2_0_1_0_0_1 : CutState := ⟨11,[273,6152,9217,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,8226]),(false,[578]),(false,[140,1036]),(false,[148,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,2128]),(false,[352,2144])],0,10⟩
theorem f2436_children_r4_1_2_0_1_0_0_1 : frontier 4 4 f2436_state_r4_1_2_0_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_1_0_0_1 : cutEval 4 f2436_state_r4_1_2_0_1_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_2_0_1_0_0_1]
  rfl
def f2436_state_r4_1_2_0_1_0_0_2 : CutState := ⟨11,[2065,6152,9217,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,1036]),(false,[148,276,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336]),(false,[352,2144])],0,10⟩
theorem f2436_children_r4_1_2_0_1_0_0_2 : frontier 4 4 f2436_state_r4_1_2_0_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_1_0_0_2 : cutEval 4 f2436_state_r4_1_2_0_1_0_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_2_0_1_0_0_2]
  rfl
end ShanDenseSearch
