import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_2_3_1_0 : CutState := ⟨12,[10242,6152,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[162,1058,4130]),(false,[4162]),(false,[140,1036]),(false,[8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_1_0 : frontier 4 4 f2436_state_r3_0_2_2_3_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_1_0 : cutEval 4 f2436_state_r3_0_2_2_3_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_3_1_0]
  rfl
def f2436_state_r3_0_2_2_3_1_1 : CutState := ⟨12,[10244,6152,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[]),(false,[2082]),(false,[2114]),(false,[140,1036]),(false,[1044]),(false,[164,292,1060]),(false,[196,324]),(false,[]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_1_1 : frontier 4 1 f2436_state_r3_0_2_2_3_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_1_1 : cutEval 4 f2436_state_r3_0_2_2_3_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_1_1]
  rfl
def f2436_state_r3_0_2_2_3_1_2 : CutState := ⟨12,[10256,6152,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[2082]),(false,[2114,4162]),(false,[140,1036]),(false,[1044]),(false,[292,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[352,2144])],0,11⟩
theorem f2436_children_r3_0_2_2_3_1_2 : frontier 4 4 f2436_state_r3_0_2_2_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_1_2 : cutEval 4 f2436_state_r3_0_2_2_3_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_3_1_2]
  rfl
def f2436_state_r3_0_2_2_3_1_3 : CutState := ⟨12,[6152,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_3_1_3 : frontier 4 1 f2436_state_r3_0_2_2_3_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_1_3 : cutEval 4 f2436_state_r3_0_2_2_3_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_1_3]
  rfl
def f2436_state_r3_0_2_2_3_1 : CutState := ⟨13,[6152,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_3_1 : frontier 4 1 f2436_state_r3_0_2_2_3_1 = [f2436_state_r3_0_2_2_3_1_0, f2436_state_r3_0_2_2_3_1_1, f2436_state_r3_0_2_2_3_1_2, f2436_state_r3_0_2_2_3_1_3] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_1 : cutEval 4 f2436_state_r3_0_2_2_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_1]
  simp [f2436_done_r3_0_2_2_3_1_0, f2436_done_r3_0_2_2_3_1_1, f2436_done_r3_0_2_2_3_1_2, f2436_done_r3_0_2_2_3_1_3]
def f2436_state_r3_0_2_2_3_2_0_0 : CutState := ⟨11,[145,10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,4130]),(false,[4162]),(false,[140,1036]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[1104,8272]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_2_3_2_0_0 : frontier 4 3 f2436_state_r3_0_2_2_3_2_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0_0 : cutEval 4 f2436_state_r3_0_2_2_3_2_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_3_2_0_0]
  rfl
def f2436_state_r3_0_2_2_3_2_0_1 : CutState := ⟨11,[529,10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,4129]),(false,[138,522,1034,4106]),(false,[1042]),(false,[162]),(false,[]),(false,[1036,2060]),(false,[8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r3_0_2_2_3_2_0_1 : frontier 4 3 f2436_state_r3_0_2_2_3_2_0_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0_1 : cutEval 4 f2436_state_r3_0_2_2_3_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_3_2_0_1]
  rfl
def f2436_state_r3_0_2_2_3_2_0_2 : CutState := ⟨11,[1041,10242,6160,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,522,1034,4106]),(false,[530]),(false,[4130]),(false,[4162]),(false,[140,1036,2060]),(false,[8212]),(false,[292,2084]),(false,[324,2116,8260]),(false,[8272]),(false,[])],0,10⟩
theorem f2436_children_r3_0_2_2_3_2_0_2 : frontier 4 3 f2436_state_r3_0_2_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_2_0_2 : cutEval 4 f2436_state_r3_0_2_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_2_2_3_2_0_2]
  rfl
end ShanDenseSearch
