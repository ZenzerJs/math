import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block36
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_2_3_2_0_3 : CutState := ⟨11,[8209,10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[]),(false,[292,2084]),(false,[324,2116,8260]),(false,[1104]),(false,[2144])],0,10⟩
theorem f2436_children_r3_0_2_2_3_2_0_3 : frontier 4 3 f2436_state_r3_0_2_2_3_2_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0_3 : cutEval 4 f2436_state_r3_0_2_2_3_2_0_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_3_2_0_3]
  rfl
def f2436_state_r3_0_2_2_3_2_0_4 : CutState := ⟨11,[10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_2_0_4 : frontier 4 4 f2436_state_r3_0_2_2_3_2_0_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0_4 : cutEval 4 f2436_state_r3_0_2_2_3_2_0_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_3_2_0_4]
  rfl
def f2436_state_r3_0_2_2_3_2_0 : CutState := ⟨12,[10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_2_0 : frontier 4 1 f2436_state_r3_0_2_2_3_2_0 = [f2436_state_r3_0_2_2_3_2_0_0, f2436_state_r3_0_2_2_3_2_0_1, f2436_state_r3_0_2_2_3_2_0_2, f2436_state_r3_0_2_2_3_2_0_3, f2436_state_r3_0_2_2_3_2_0_4] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0 : cutEval 4 f2436_state_r3_0_2_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_2_0]
  simp [f2436_done_r3_0_2_2_3_2_0_0, f2436_done_r3_0_2_2_3_2_0_1, f2436_done_r3_0_2_2_3_2_0_2, f2436_done_r3_0_2_2_3_2_0_3, f2436_done_r3_0_2_2_3_2_0_4]
def f2436_state_r3_0_2_2_3_2_1 : CutState := ⟨12,[10244,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[164,292]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_2_1 : frontier 4 4 f2436_state_r3_0_2_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_1 : cutEval 4 f2436_state_r3_0_2_2_3_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_3_2_1]
  rfl
def f2436_state_r3_0_2_2_3_2_2 : CutState := ⟨12,[6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_3_2_2 : frontier 4 1 f2436_state_r3_0_2_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_2 : cutEval 4 f2436_state_r3_0_2_2_3_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_2_2]
  rfl
def f2436_state_r3_0_2_2_3_2 : CutState := ⟨13,[6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529,1041,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_3_2 : frontier 4 1 f2436_state_r3_0_2_2_3_2 = [f2436_state_r3_0_2_2_3_2_0, f2436_state_r3_0_2_2_3_2_1, f2436_state_r3_0_2_2_3_2_2] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2 : cutEval 4 f2436_state_r3_0_2_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_2]
  simp [f2436_done_r3_0_2_2_3_2_0, f2436_done_r3_0_2_2_3_2_1, f2436_done_r3_0_2_2_3_2_2]
def f2436_state_r3_0_2_2_3_3 : CutState := ⟨13,[6176,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[]),(false,[164,292,1060]),(false,[196,324,2116,8260]),(false,[]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r3_0_2_2_3_3 : frontier 4 1 f2436_state_r3_0_2_2_3_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_3 : cutEval 4 f2436_state_r3_0_2_2_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_3]
  rfl
def f2436_state_r3_0_2_2_3_4 : CutState := ⟨13,[8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[1104,8272]),(false,[224,352,1120,2144])],2,11⟩
theorem f2436_children_r3_0_2_2_3_4 : frontier 4 1 f2436_state_r3_0_2_2_3_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_4 : cutEval 4 f2436_state_r3_0_2_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_4]
  rfl
end ShanDenseSearch
