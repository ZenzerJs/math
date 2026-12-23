import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep14Block49
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r14_1_2_1_1_1_1 : CutState := ⟨12,[10256,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[1042]),(false,[8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,4116]),(false,[2084]),(false,[196,2116,4164]),(false,[208,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r14_1_2_1_1_1_1 : frontier 4 5 f2436_state_r14_1_2_1_1_1_1 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_1 : cutEval 4 f2436_state_r14_1_2_1_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_1_2_1_1_1_1]
  rfl
def f2436_state_r14_1_2_1_1_1_2 : CutState := ⟨12,[10272,8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138]),(false,[8210]),(false,[1058]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[8272]),(false,[224,1120])],0,11⟩
theorem f2436_children_r14_1_2_1_1_1_2 : frontier 4 5 f2436_state_r14_1_2_1_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_2 : cutEval 4 f2436_state_r14_1_2_1_1_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r14_1_2_1_1_1_2]
  rfl
def f2436_state_r14_1_2_1_1_1_3 : CutState := ⟨12,[8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_1_1_3 : frontier 4 1 f2436_state_r14_1_2_1_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1_3 : cutEval 4 f2436_state_r14_1_2_1_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_1_3]
  rfl
def f2436_state_r14_1_2_1_1_1 : CutState := ⟨13,[8708,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_1_1 : frontier 4 1 f2436_state_r14_1_2_1_1_1 = [f2436_state_r14_1_2_1_1_1_0, f2436_state_r14_1_2_1_1_1_1, f2436_state_r14_1_2_1_1_1_2, f2436_state_r14_1_2_1_1_1_3] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_1 : cutEval 4 f2436_state_r14_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_1]
  simp [f2436_done_r14_1_2_1_1_1_0, f2436_done_r14_1_2_1_1_1_1, f2436_done_r14_1_2_1_1_1_2, f2436_done_r14_1_2_1_1_1_3]
def f2436_state_r14_1_2_1_1_2 : CutState := ⟨13,[8720,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,1104]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r14_1_2_1_1_2 : frontier 4 4 f2436_state_r14_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_2 : cutEval 4 f2436_state_r14_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_1_2]
  rfl
def f2436_state_r14_1_2_1_1_3 : CutState := ⟨13,[8736,4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[1104,8272]),(false,[224,1120])],1,11⟩
theorem f2436_children_r14_1_2_1_1_3 : frontier 4 4 f2436_state_r14_1_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_3 : cutEval 4 f2436_state_r14_1_2_1_1_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r14_1_2_1_1_3]
  rfl
def f2436_state_r14_1_2_1_1_4 : CutState := ⟨13,[4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_2_1_1_4 : frontier 4 1 f2436_state_r14_1_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r14_1_2_1_1_4 : cutEval 4 f2436_state_r14_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1_4]
  rfl
def f2436_state_r14_1_2_1_1 : CutState := ⟨14,[4610,1544,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,1104,8272]),(false,[224,1120,8288])],2,11⟩
theorem f2436_children_r14_1_2_1_1 : frontier 4 1 f2436_state_r14_1_2_1_1 = [f2436_state_r14_1_2_1_1_0, f2436_state_r14_1_2_1_1_1, f2436_state_r14_1_2_1_1_2, f2436_state_r14_1_2_1_1_3, f2436_state_r14_1_2_1_1_4] := by decide +kernel
theorem f2436_done_r14_1_2_1_1 : cutEval 4 f2436_state_r14_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r14_1_2_1_1]
  simp [f2436_done_r14_1_2_1_1_0, f2436_done_r14_1_2_1_1_1, f2436_done_r14_1_2_1_1_2, f2436_done_r14_1_2_1_1_3, f2436_done_r14_1_2_1_1_4]
end ShanDenseSearch
