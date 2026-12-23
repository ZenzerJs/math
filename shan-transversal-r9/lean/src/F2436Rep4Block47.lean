import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_0_3_0_0 : CutState := ⟨12,[6152,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090]),(false,[140,524,1036]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r4_1_2_0_3_0_0 : frontier 4 1 f2436_state_r4_1_2_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_0 : cutEval 4 f2436_state_r4_1_2_0_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0_0]
  rfl
def f2436_state_r4_1_2_0_3_0_1_0 : CutState := ⟨11,[145,6160,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,2081]),(false,[138,522,1034,4106]),(false,[530,8210]),(false,[162,4130]),(false,[194,578,1090]),(false,[140,524]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r4_1_2_0_3_0_1_0 : frontier 4 4 f2436_state_r4_1_2_0_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_1_0 : cutEval 4 f2436_state_r4_1_2_0_3_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_2_0_3_0_1_0]
  rfl
def f2436_state_r4_1_2_0_3_0_1_1 : CutState := ⟨11,[273,6160,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,2081]),(false,[138,522,1034]),(false,[530,8210]),(false,[162,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r4_1_2_0_3_0_1_1 : frontier 4 4 f2436_state_r4_1_2_0_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_1_1 : cutEval 4 f2436_state_r4_1_2_0_3_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_1_2_0_3_0_1_1]
  rfl
def f2436_state_r4_1_2_0_3_0_1_2 : CutState := ⟨11,[6160,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530,8210]),(false,[162,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r4_1_2_0_3_0_1_2 : frontier 4 1 f2436_state_r4_1_2_0_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_1_2 : cutEval 4 f2436_state_r4_1_2_0_3_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0_1_2]
  rfl
def f2436_state_r4_1_2_0_3_0_1 : CutState := ⟨12,[6160,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530,8210]),(false,[162,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r4_1_2_0_3_0_1 : frontier 4 1 f2436_state_r4_1_2_0_3_0_1 = [f2436_state_r4_1_2_0_3_0_1_0, f2436_state_r4_1_2_0_3_0_1_1, f2436_state_r4_1_2_0_3_0_1_2] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_1 : cutEval 4 f2436_state_r4_1_2_0_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0_1]
  simp [f2436_done_r4_1_2_0_3_0_1_0, f2436_done_r4_1_2_0_3_0_1_1, f2436_done_r4_1_2_0_3_0_1_2]
def f2436_state_r4_1_2_0_3_0_2 : CutState := ⟨12,[6176,9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[530]),(false,[162,1058]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,292]),(false,[]),(false,[]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r4_1_2_0_3_0_2 : frontier 4 1 f2436_state_r4_1_2_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_2 : cutEval 4 f2436_state_r4_1_2_0_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0_2]
  rfl
def f2436_state_r4_1_2_0_3_0_3 : CutState := ⟨12,[9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_1_2_0_3_0_3 : frontier 4 1 f2436_state_r4_1_2_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0_3 : cutEval 4 f2436_state_r4_1_2_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0_3]
  rfl
def f2436_state_r4_1_2_0_3_0 : CutState := ⟨13,[9217,8736,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r4_1_2_0_3_0 : frontier 4 1 f2436_state_r4_1_2_0_3_0 = [f2436_state_r4_1_2_0_3_0_0, f2436_state_r4_1_2_0_3_0_1, f2436_state_r4_1_2_0_3_0_2, f2436_state_r4_1_2_0_3_0_3] := by decide +kernel
theorem f2436_done_r4_1_2_0_3_0 : cutEval 4 f2436_state_r4_1_2_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_3_0]
  simp [f2436_done_r4_1_2_0_3_0_0, f2436_done_r4_1_2_0_3_0_1, f2436_done_r4_1_2_0_3_0_2, f2436_done_r4_1_2_0_3_0_3]
end ShanDenseSearch
