import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep12Block06
import F2436Rep12Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r12_0_2_1_0_4 : CutState := ⟨13,[4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_1_0_4 : frontier 4 1 f2436_state_r12_0_2_1_0_4 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_0_4 : cutEval 4 f2436_state_r12_0_2_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0_4]
  rfl
def f2436_state_r12_0_2_1_0 : CutState := ⟨14,[4609,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_1_0 : frontier 4 1 f2436_state_r12_0_2_1_0 = [f2436_state_r12_0_2_1_0_0, f2436_state_r12_0_2_1_0_1, f2436_state_r12_0_2_1_0_2, f2436_state_r12_0_2_1_0_3, f2436_state_r12_0_2_1_0_4] := by decide +kernel
theorem f2436_done_r12_0_2_1_0 : cutEval 4 f2436_state_r12_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_0]
  simp [f2436_done_r12_0_2_1_0_0, f2436_done_r12_0_2_1_0_1, f2436_done_r12_0_2_1_0_2, f2436_done_r12_0_2_1_0_3, f2436_done_r12_0_2_1_0_4]
def f2436_state_r12_0_2_1_1 : CutState := ⟨14,[4610,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[2066]),(false,[2082]),(false,[2114]),(false,[140,1036,4108]),(false,[148,1044,4116]),(false,[164,1060,4132]),(false,[4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r12_0_2_1_1 : frontier 4 3 f2436_state_r12_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_1 : cutEval 4 f2436_state_r12_0_2_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_1_1]
  rfl
def f2436_state_r12_0_2_1_2 : CutState := ⟨14,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r12_0_2_1_2 : frontier 4 4 f2436_state_r12_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_2 : cutEval 4 f2436_state_r12_0_2_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r12_0_2_1_2]
  rfl
def f2436_state_r12_0_2_1_3 : CutState := ⟨14,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_0_2_1_3 : frontier 4 1 f2436_state_r12_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r12_0_2_1_3 : cutEval 4 f2436_state_r12_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1_3]
  rfl
def f2436_state_r12_0_2_1 : CutState := ⟨15,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[6146,6152,6160,6176]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r12_0_2_1 : frontier 4 1 f2436_state_r12_0_2_1 = [f2436_state_r12_0_2_1_0, f2436_state_r12_0_2_1_1, f2436_state_r12_0_2_1_2, f2436_state_r12_0_2_1_3] := by decide +kernel
theorem f2436_done_r12_0_2_1 : cutEval 4 f2436_state_r12_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r12_0_2_1]
  simp [f2436_done_r12_0_2_1_0, f2436_done_r12_0_2_1_1, f2436_done_r12_0_2_1_2, f2436_done_r12_0_2_1_3]
def f2436_state_r12_0_2_2_0_0_0 : CutState := ⟨12,[10244,6146,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[274,8210]),(false,[290,8226]),(false,[]),(false,[140,1036,4108]),(false,[148,276,532,4116]),(false,[164,292,548,4132]),(false,[196,4164]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_2_0_0_0 : frontier 4 3 f2436_state_r12_0_2_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_0_0 : cutEval 4 f2436_state_r12_0_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r12_0_2_2_0_0_0]
  rfl
def f2436_state_r12_0_2_2_0_0_1 : CutState := ⟨12,[10256,6146,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,530,1042]),(false,[290,8226]),(false,[194]),(false,[140,1036,4108]),(false,[148,276,532,4116]),(false,[292,2084]),(false,[196,2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r12_0_2_2_0_0_1 : frontier 4 5 f2436_state_r12_0_2_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r12_0_2_2_0_0_1 : cutEval 4 f2436_state_r12_0_2_2_0_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r12_0_2_2_0_0_1]
  rfl
end ShanDenseSearch
