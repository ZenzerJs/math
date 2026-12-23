import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block41
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_2_1_1_1 : CutState := ⟨13,[9218,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[]),(false,[]),(false,[]),(false,[140,1036,2060,4108]),(false,[148]),(false,[164]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r1_1_2_1_1_1 : frontier 4 1 f2436_state_r1_1_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_1_1 : cutEval 4 f2436_state_r1_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_1_1]
  rfl
def f2436_state_r1_1_2_1_1_2 : CutState := ⟨13,[9232,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r1_1_2_1_1_2 : frontier 4 1 f2436_state_r1_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_1_2 : cutEval 4 f2436_state_r1_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_1_2]
  rfl
def f2436_state_r1_1_2_1_1_3 : CutState := ⟨13,[9248,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r1_1_2_1_1_3 : frontier 4 1 f2436_state_r1_1_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_1_3 : cutEval 4 f2436_state_r1_1_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_1_3]
  rfl
def f2436_state_r1_1_2_1_1_4 : CutState := ⟨13,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_1_2_1_1_4 : frontier 4 1 f2436_state_r1_1_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_1_4 : cutEval 4 f2436_state_r1_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_1_4]
  rfl
def f2436_state_r1_1_2_1_1 : CutState := ⟨14,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r1_1_2_1_1 : frontier 4 1 f2436_state_r1_1_2_1_1 = [f2436_state_r1_1_2_1_1_0, f2436_state_r1_1_2_1_1_1, f2436_state_r1_1_2_1_1_2, f2436_state_r1_1_2_1_1_3, f2436_state_r1_1_2_1_1_4] := by decide +kernel
theorem f2436_done_r1_1_2_1_1 : cutEval 4 f2436_state_r1_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_1]
  simp [f2436_done_r1_1_2_1_1_0, f2436_done_r1_1_2_1_1_1, f2436_done_r1_1_2_1_1_2, f2436_done_r1_1_2_1_1_3, f2436_done_r1_1_2_1_1_4]
def f2436_state_r1_1_2_1_2 : CutState := ⟨14,[8720,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r1_1_2_1_2 : frontier 4 6 f2436_state_r1_1_2_1_2 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_2 : cutEval 4 f2436_state_r1_1_2_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r1_1_2_1_2]
  rfl
def f2436_state_r1_1_2_1_3_0 : CutState := ⟨13,[9217,8736,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,273,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r1_1_2_1_3_0 : frontier 4 1 f2436_state_r1_1_2_1_3_0 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_3_0 : cutEval 4 f2436_state_r1_1_2_1_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_3_0]
  rfl
def f2436_state_r1_1_2_1_3_1 : CutState := ⟨13,[9218,8736,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138]),(false,[]),(false,[162]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[164]),(false,[196]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r1_1_2_1_3_1 : frontier 4 1 f2436_state_r1_1_2_1_3_1 = [] := by decide +kernel
theorem f2436_done_r1_1_2_1_3_1 : cutEval 4 f2436_state_r1_1_2_1_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_1_3_1]
  rfl
end ShanDenseSearch
