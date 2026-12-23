import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block29
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_4_0_1_0 : CutState := ⟨12,[10242,6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[162,290,4130]),(false,[194,322]),(false,[140,524,1036,2060,4108]),(false,[8212]),(false,[292,2084]),(false,[324,8260]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_4_0_1_0 : frontier 4 1 f2436_state_r0_0_2_4_0_1_0 = [f2436_state_r0_0_2_4_0_1_0_0, f2436_state_r0_0_2_4_0_1_0_1, f2436_state_r0_0_2_4_0_1_0_2] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_0 : cutEval 4 f2436_state_r0_0_2_4_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_4_0_1_0]
  simp [f2436_done_r0_0_2_4_0_1_0_0, f2436_done_r0_0_2_4_0_1_0_1, f2436_done_r0_0_2_4_0_1_0_2]
def f2436_state_r0_0_2_4_0_1_1_0 : CutState := ⟨11,[145,10244,6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[4129]),(false,[138,1034,4106]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,292,4132]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r0_0_2_4_0_1_1_0 : frontier 4 3 f2436_state_r0_0_2_4_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_1_0 : cutEval 4 f2436_state_r0_0_2_4_0_1_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_4_0_1_1_0]
  rfl
def f2436_state_r0_0_2_4_0_1_1_1 : CutState := ⟨11,[529,10244,6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[522,1034,2058,4106]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[1044]),(false,[164,292]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,10⟩
theorem f2436_children_r0_0_2_4_0_1_1_1 : frontier 4 4 f2436_state_r0_0_2_4_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_1_1 : cutEval 4 f2436_state_r0_0_2_4_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_4_0_1_1_1]
  rfl
def f2436_state_r0_0_2_4_0_1_1_2 : CutState := ⟨11,[10244,6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,292,4132]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_4_0_1_1_2 : frontier 4 4 f2436_state_r0_0_2_4_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_1_2 : cutEval 4 f2436_state_r0_0_2_4_0_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_4_0_1_1_2]
  rfl
def f2436_state_r0_0_2_4_0_1_1 : CutState := ⟨12,[10244,6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[8210]),(false,[290,2082]),(false,[322,8258]),(false,[140,524,1036,4108]),(false,[532,1044]),(false,[164,292,4132]),(false,[196,324]),(false,[1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_4_0_1_1 : frontier 4 1 f2436_state_r0_0_2_4_0_1_1 = [f2436_state_r0_0_2_4_0_1_1_0, f2436_state_r0_0_2_4_0_1_1_1, f2436_state_r0_0_2_4_0_1_1_2] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_1 : cutEval 4 f2436_state_r0_0_2_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_4_0_1_1]
  simp [f2436_done_r0_0_2_4_0_1_1_0, f2436_done_r0_0_2_4_0_1_1_1, f2436_done_r0_0_2_4_0_1_1_2]
def f2436_state_r0_0_2_4_0_1_2 : CutState := ⟨12,[6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r0_0_2_4_0_1_2 : frontier 4 1 f2436_state_r0_0_2_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1_2 : cutEval 4 f2436_state_r0_0_2_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_4_0_1_2]
  rfl
def f2436_state_r0_0_2_4_0_1 : CutState := ⟨13,[6160,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,529]),(false,[161,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[162,290,2082,4130]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532,1044,8212]),(false,[164,292,2084,4132]),(false,[196,324,8260]),(false,[1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r0_0_2_4_0_1 : frontier 4 1 f2436_state_r0_0_2_4_0_1 = [f2436_state_r0_0_2_4_0_1_0, f2436_state_r0_0_2_4_0_1_1, f2436_state_r0_0_2_4_0_1_2] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_1 : cutEval 4 f2436_state_r0_0_2_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_4_0_1]
  simp [f2436_done_r0_0_2_4_0_1_0, f2436_done_r0_0_2_4_0_1_1, f2436_done_r0_0_2_4_0_1_2]
def f2436_state_r0_0_2_4_0_2 : CutState := ⟨13,[6176,9217,8736,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,529,4113]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,290,1058]),(false,[194,322,8258]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[164,292,1060]),(false,[196,324,8260]),(false,[]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r0_0_2_4_0_2 : frontier 4 6 f2436_state_r0_0_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_4_0_2 : cutEval 4 f2436_state_r0_0_2_4_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_2_4_0_2]
  rfl
end ShanDenseSearch
