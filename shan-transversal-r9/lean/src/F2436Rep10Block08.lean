import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep10Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r10_0_2_1_2_4 : CutState := ⟨13,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r10_0_2_1_2_4 : frontier 4 1 f2436_state_r10_0_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r10_0_2_1_2_4 : cutEval 4 f2436_state_r10_0_2_1_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_1_2_4]
  rfl
def f2436_state_r10_0_2_1_2 : CutState := ⟨14,[4616,2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r10_0_2_1_2 : frontier 4 1 f2436_state_r10_0_2_1_2 = [f2436_state_r10_0_2_1_2_0, f2436_state_r10_0_2_1_2_1, f2436_state_r10_0_2_1_2_2, f2436_state_r10_0_2_1_2_3, f2436_state_r10_0_2_1_2_4] := by decide +kernel
theorem f2436_done_r10_0_2_1_2 : cutEval 4 f2436_state_r10_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_1_2]
  simp [f2436_done_r10_0_2_1_2_0, f2436_done_r10_0_2_1_2_1, f2436_done_r10_0_2_1_2_2, f2436_done_r10_0_2_1_2_3, f2436_done_r10_0_2_1_2_4]
def f2436_state_r10_0_2_1_3 : CutState := ⟨14,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8720,8736]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_0_2_1_3 : frontier 4 1 f2436_state_r10_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_1_3 : cutEval 4 f2436_state_r10_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_1_3]
  rfl
def f2436_state_r10_0_2_1 : CutState := ⟨15,[2564,8456,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[8705,8706,8720,8736]),(true,[10242,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r10_0_2_1 : frontier 4 1 f2436_state_r10_0_2_1 = [f2436_state_r10_0_2_1_0, f2436_state_r10_0_2_1_1, f2436_state_r10_0_2_1_2, f2436_state_r10_0_2_1_3] := by decide +kernel
theorem f2436_done_r10_0_2_1 : cutEval 4 f2436_state_r10_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r10_0_2_1]
  simp [f2436_done_r10_0_2_1_0, f2436_done_r10_0_2_1_1, f2436_done_r10_0_2_1_2, f2436_done_r10_0_2_1_3]
def f2436_state_r10_0_2_2_0_0 : CutState := ⟨13,[8706,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[532,1044,8212]),(false,[548,1060,8228]),(false,[]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_0_0 : frontier 4 5 f2436_state_r10_0_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_0_0 : cutEval 4 f2436_state_r10_0_2_2_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_2_0_0]
  rfl
def f2436_state_r10_0_2_2_0_1 : CutState := ⟨13,[8708,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,1036,4108]),(false,[148,276,1044,2068,4116]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_0_1 : frontier 4 5 f2436_state_r10_0_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_0_1 : cutEval 4 f2436_state_r10_0_2_2_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r10_0_2_2_0_1]
  rfl
def f2436_state_r10_0_2_2_0_2 : CutState := ⟨13,[8720,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,2066,4114]),(false,[546,1058,8226]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[148,276,1044,2068,4116]),(false,[548,1060,8228]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r10_0_2_2_0_2 : frontier 4 4 f2436_state_r10_0_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_0_2 : cutEval 4 f2436_state_r10_0_2_2_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_0_2]
  rfl
def f2436_state_r10_0_2_2_0_3 : CutState := ⟨13,[8736,4609,2568,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,290,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,1036,4108]),(false,[532,1044,8212]),(false,[164,292,1060,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r10_0_2_2_0_3 : frontier 4 4 f2436_state_r10_0_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r10_0_2_2_0_3 : cutEval 4 f2436_state_r10_0_2_2_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r10_0_2_2_0_3]
  rfl
end ShanDenseSearch
