import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_0_2_0 : CutState := ⟨13,[8705,4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[164,4132]),(false,[]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_1_2_0_2_0 : frontier 4 4 f2436_state_r14_1_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_2_0 : cutEval 4 f2436_state_r14_1_2_0_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_0_2_0]
  rfl
def f2436_state_r14_1_2_0_2_1 : CutState := ⟨13,[8708,4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[8210]),(false,[8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_1_2_0_2_1 : frontier 4 4 f2436_state_r14_1_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_2_1 : cutEval 4 f2436_state_r14_1_2_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_0_2_1]
  rfl
def f2436_state_r14_1_2_0_2_2 : CutState := ⟨13,[8720,4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,4114]),(false,[8226]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[]),(false,[196,4164]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r14_1_2_0_2_2 : frontier 4 1 f2436_state_r14_1_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_2_2 : cutEval 4 f2436_state_r14_1_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0_2_2]
  rfl
def f2436_state_r14_1_2_0_2_3 : CutState := ⟨13,[8736,4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[8210]),(false,[162,4130]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[]),(false,[164,4132]),(false,[196,4164]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_1_2_0_2_3 : frontier 4 1 f2436_state_r14_1_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_2_3 : cutEval 4 f2436_state_r14_1_2_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0_2_3]
  rfl
def f2436_state_r14_1_2_0_2_4 : CutState := ⟨13,[4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r14_1_2_0_2_4 : frontier 4 1 f2436_state_r14_1_2_0_2_4 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_2_4 : cutEval 4 f2436_state_r14_1_2_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0_2_4]
  rfl
def f2436_state_r14_1_2_0_2 : CutState := ⟨14,[4616,1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,1036,2060]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r14_1_2_0_2 : frontier 4 1 f2436_state_r14_1_2_0_2 = [f2436_state_r14_1_2_0_2_0, f2436_state_r14_1_2_0_2_1, f2436_state_r14_1_2_0_2_2, f2436_state_r14_1_2_0_2_3, f2436_state_r14_1_2_0_2_4] := by decide +kernel
theorem f2436_done_r14_1_2_0_2 : cutEval 4 f2436_state_r14_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0_2]
  simp [f2436_done_r14_1_2_0_2_0, f2436_done_r14_1_2_0_2_1, f2436_done_r14_1_2_0_2_2, f2436_done_r14_1_2_0_2_3, f2436_done_r14_1_2_0_2_4]
def f2436_state_r14_1_2_0_3 : CutState := ⟨14,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r14_1_2_0_3 : frontier 4 1 f2436_state_r14_1_2_0_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_0_3 : cutEval 4 f2436_state_r14_1_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0_3]
  rfl
def f2436_state_r14_1_2_0 : CutState := ⟨15,[1538,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616]),(true,[8705,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,4106]),(false,[146,4114,8210]),(false,[162,4130,8226]),(false,[194,4162,8258]),(false,[140,524,1036,2060,4108]),(false,[148,4116]),(false,[164,4132]),(false,[196,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r14_1_2_0 : frontier 4 1 f2436_state_r14_1_2_0 = [f2436_state_r14_1_2_0_0, f2436_state_r14_1_2_0_1, f2436_state_r14_1_2_0_2, f2436_state_r14_1_2_0_3] := by decide +kernel
theorem f2436_done_r14_1_2_0 : cutEval 4 f2436_state_r14_1_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_0]
  simp [f2436_done_r14_1_2_0_0, f2436_done_r14_1_2_0_1, f2436_done_r14_1_2_0_2, f2436_done_r14_1_2_0_3]
end ShanDenseSearch
