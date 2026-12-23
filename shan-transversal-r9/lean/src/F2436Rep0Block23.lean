import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block21
import F2436Rep0Block22
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_2_0_0_2 : CutState := ⟨12,[10272,6152,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[8210]),(false,[546,1058]),(false,[8258]),(false,[140,1036]),(false,[276,2068]),(false,[164,292,1060,4132]),(false,[196,324]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r0_0_2_2_0_0_2 : frontier 4 1 f2436_state_r0_0_2_2_0_0_2 = [f2436_state_r0_0_2_2_0_0_2_0, f2436_state_r0_0_2_2_0_0_2_1, f2436_state_r0_0_2_2_0_0_2_2, f2436_state_r0_0_2_2_0_0_2_3] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_0_2 : cutEval 4 f2436_state_r0_0_2_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_0_2]
  simp [f2436_done_r0_0_2_2_0_0_2_0, f2436_done_r0_0_2_2_0_0_2_1, f2436_done_r0_0_2_2_0_0_2_2, f2436_done_r0_0_2_2_0_0_2_3]
def f2436_state_r0_0_2_2_0_0_3 : CutState := ⟨12,[6152,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_2_2_0_0_3 : frontier 4 1 f2436_state_r0_0_2_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_0_3 : cutEval 4 f2436_state_r0_0_2_2_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_0_3]
  rfl
def f2436_state_r0_0_2_2_0_0 : CutState := ⟨13,[6152,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_0_2_2_0_0 : frontier 4 1 f2436_state_r0_0_2_2_0_0 = [f2436_state_r0_0_2_2_0_0_0, f2436_state_r0_0_2_2_0_0_1, f2436_state_r0_0_2_2_0_0_2, f2436_state_r0_0_2_2_0_0_3] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_0 : cutEval 4 f2436_state_r0_0_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_0]
  simp [f2436_done_r0_0_2_2_0_0_0, f2436_done_r0_0_2_2_0_0_1, f2436_done_r0_0_2_2_0_0_2, f2436_done_r0_0_2_2_0_0_3]
def f2436_state_r0_0_2_2_0_1_0 : CutState := ⟨12,[10242,6160,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,522,1034,4106]),(false,[530,1042]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[276]),(false,[292,2084]),(false,[324]),(false,[208,336,1104,8272]),(false,[352,2144])],0,11⟩
theorem f2436_children_r0_0_2_2_0_1_0 : frontier 4 4 f2436_state_r0_0_2_2_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_1_0 : cutEval 4 f2436_state_r0_0_2_2_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_2_0_1_0]
  rfl
def f2436_state_r0_0_2_2_0_1_1_0 : CutState := ⟨11,[145,10272,6160,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[545,4129]),(false,[138,1034,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[196,324]),(false,[336,8272]),(false,[352])],0,10⟩
theorem f2436_children_r0_0_2_2_0_1_1_0 : frontier 4 2 f2436_state_r0_0_2_2_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_1_1_0 : cutEval 4 f2436_state_r0_0_2_2_0_1_1_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_2_2_0_1_1_0]
  rfl
def f2436_state_r0_0_2_2_0_1_1_1 : CutState := ⟨11,[529,10272,6160,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,4129]),(false,[522,1034,2058,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[1036,2060,4108]),(false,[276]),(false,[164,292]),(false,[324]),(false,[336,8272]),(false,[352])],0,10⟩
theorem f2436_children_r0_0_2_2_0_1_1_1 : frontier 4 4 f2436_state_r0_0_2_2_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_1_1_1 : cutEval 4 f2436_state_r0_0_2_2_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_2_2_0_1_1_1]
  rfl
def f2436_state_r0_0_2_2_0_1_1_2 : CutState := ⟨11,[10272,6160,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[196,324]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r0_0_2_2_0_1_1_2 : frontier 4 3 f2436_state_r0_0_2_2_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_1_1_2 : cutEval 4 f2436_state_r0_0_2_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_2_0_1_1_2]
  rfl
def f2436_state_r0_0_2_2_0_1_1 : CutState := ⟨12,[10272,6160,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[196,324]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r0_0_2_2_0_1_1 : frontier 4 1 f2436_state_r0_0_2_2_0_1_1 = [f2436_state_r0_0_2_2_0_1_1_0, f2436_state_r0_0_2_2_0_1_1_1, f2436_state_r0_0_2_2_0_1_1_2] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_1_1 : cutEval 4 f2436_state_r0_0_2_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_1_1]
  simp [f2436_done_r0_0_2_2_0_1_1_0, f2436_done_r0_0_2_2_0_1_1_1, f2436_done_r0_0_2_2_0_1_1_2]
end ShanDenseSearch
