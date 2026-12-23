import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block69
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_1_2_2_2_1 : CutState := ⟨13,[6160,9232,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,529]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[148,276]),(false,[292]),(false,[196,324,2116,4164]),(false,[208,336]),(false,[352])],1,11⟩
theorem f2436_children_r0_1_2_2_2_1 : frontier 4 5 f2436_state_r0_1_2_2_2_1 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_2_1 : cutEval 4 f2436_state_r0_1_2_2_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_2_2_2_1]
  rfl
def f2436_state_r0_1_2_2_2_2 : CutState := ⟨13,[9232,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_2_2_2_2 : frontier 4 1 f2436_state_r0_1_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_2_2 : cutEval 4 f2436_state_r0_1_2_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_2_2]
  rfl
def f2436_state_r0_1_2_2_2 : CutState := ⟨14,[9232,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[196,324,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r0_1_2_2_2 : frontier 4 1 f2436_state_r0_1_2_2_2 = [f2436_state_r0_1_2_2_2_0, f2436_state_r0_1_2_2_2_1, f2436_state_r0_1_2_2_2_2] := by decide +kernel
theorem f2436_done_r0_1_2_2_2 : cutEval 4 f2436_state_r0_1_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_2]
  simp [f2436_done_r0_1_2_2_2_0, f2436_done_r0_1_2_2_2_1, f2436_done_r0_1_2_2_2_2]
def f2436_state_r0_1_2_2_3_0 : CutState := ⟨13,[6145,9248,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256]),(false,[145,273,529,1041,8209]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r0_1_2_2_3_0 : frontier 4 5 f2436_state_r0_1_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_3_0 : cutEval 4 f2436_state_r0_1_2_2_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_2_2_3_0]
  rfl
def f2436_state_r0_1_2_2_3_1 : CutState := ⟨13,[6176,9248,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292]),(false,[196,324,2116,4164]),(false,[336]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_1_2_2_3_1 : frontier 4 5 f2436_state_r0_1_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_3_1 : cutEval 4 f2436_state_r0_1_2_2_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_1_2_2_3_1]
  rfl
def f2436_state_r0_1_2_2_3_2 : CutState := ⟨13,[9248,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_1_2_2_3_2 : frontier 4 1 f2436_state_r0_1_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_3_2 : cutEval 4 f2436_state_r0_1_2_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_3_2]
  rfl
def f2436_state_r0_1_2_2_3 : CutState := ⟨14,[9248,8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r0_1_2_2_3 : frontier 4 1 f2436_state_r0_1_2_2_3 = [f2436_state_r0_1_2_2_3_0, f2436_state_r0_1_2_2_3_1, f2436_state_r0_1_2_2_3_2] := by decide +kernel
theorem f2436_done_r0_1_2_2_3 : cutEval 4 f2436_state_r0_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_3]
  simp [f2436_done_r0_1_2_2_3_0, f2436_done_r0_1_2_2_3_1, f2436_done_r0_1_2_2_3_2]
def f2436_state_r0_1_2_2_4 : CutState := ⟨14,[8708,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r0_1_2_2_4 : frontier 4 1 f2436_state_r0_1_2_2_4 = [] := by decide +kernel
theorem f2436_done_r0_1_2_2_4 : cutEval 4 f2436_state_r0_1_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_1_2_2_4]
  rfl
end ShanDenseSearch
