import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block23
import F2436Rep0Block24
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_2_2_0_2_2 : CutState := ⟨12,[6176,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_0_2_2_0_2_2 : frontier 4 1 f2436_state_r0_0_2_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_2_2 : cutEval 4 f2436_state_r0_0_2_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_2_2]
  rfl
def f2436_state_r0_0_2_2_0_2 : CutState := ⟨13,[6176,9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256]),(false,[145,529,4113]),(false,[161,545]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,324]),(false,[336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r0_0_2_2_0_2 : frontier 4 1 f2436_state_r0_0_2_2_0_2 = [f2436_state_r0_0_2_2_0_2_0, f2436_state_r0_0_2_2_0_2_1, f2436_state_r0_0_2_2_0_2_2] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_2 : cutEval 4 f2436_state_r0_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_2]
  simp [f2436_done_r0_0_2_2_0_2_0, f2436_done_r0_0_2_2_0_2_1, f2436_done_r0_0_2_2_0_2_2]
def f2436_state_r0_0_2_2_0_3 : CutState := ⟨13,[9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_2_0_3 : frontier 4 1 f2436_state_r0_0_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_0_3 : cutEval 4 f2436_state_r0_0_2_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0_3]
  rfl
def f2436_state_r0_0_2_2_0 : CutState := ⟨14,[9217,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_2_0 : frontier 4 1 f2436_state_r0_0_2_2_0 = [f2436_state_r0_0_2_2_0_0, f2436_state_r0_0_2_2_0_1, f2436_state_r0_0_2_2_0_2, f2436_state_r0_0_2_2_0_3] := by decide +kernel
theorem f2436_done_r0_0_2_2_0 : cutEval 4 f2436_state_r0_0_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_0]
  simp [f2436_done_r0_0_2_2_0_0, f2436_done_r0_0_2_2_0_1, f2436_done_r0_0_2_2_0_2, f2436_done_r0_0_2_2_0_3]
def f2436_state_r0_0_2_2_1 : CutState := ⟨14,[9218,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,2058,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[324]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r0_0_2_2_1 : frontier 4 3 f2436_state_r0_0_2_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_1 : cutEval 4 f2436_state_r0_0_2_2_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_2_1]
  rfl
def f2436_state_r0_0_2_2_2 : CutState := ⟨14,[9232,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10272]),(false,[145,529,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,1060]),(false,[196,324,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_0_2_2_2 : frontier 4 3 f2436_state_r0_0_2_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_2 : cutEval 4 f2436_state_r0_0_2_2_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_2_2]
  rfl
def f2436_state_r0_0_2_2_3 : CutState := ⟨14,[9248,8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_0_2_2_3 : frontier 4 3 f2436_state_r0_0_2_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_3 : cutEval 4 f2436_state_r0_0_2_2_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_2_2_3]
  rfl
def f2436_state_r0_0_2_2_4 : CutState := ⟨14,[8708,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[8258]),(false,[140,1036,2060,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_0_2_2_4 : frontier 4 1 f2436_state_r0_0_2_2_4 = [] := by decide +kernel
theorem f2436_done_r0_0_2_2_4 : cutEval 4 f2436_state_r0_0_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_2_2_4]
  rfl
end ShanDenseSearch
