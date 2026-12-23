import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block48
import F2436Rep4Block49
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_1_1_0_3 : CutState := ⟨12,[6176,9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545]),(false,[138,1034]),(false,[]),(false,[8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164]),(false,[]),(false,[336,2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r4_1_2_1_1_0_3 : frontier 4 1 f2436_state_r4_1_2_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_3 : cutEval 4 f2436_state_r4_1_2_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0_3]
  rfl
def f2436_state_r4_1_2_1_1_0_4 : CutState := ⟨12,[9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_1_1_0_4 : frontier 4 1 f2436_state_r4_1_2_1_1_0_4 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0_4 : cutEval 4 f2436_state_r4_1_2_1_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0_4]
  rfl
def f2436_state_r4_1_2_1_1_0 : CutState := ⟨13,[9217,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160,6176]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_1_1_0 : frontier 4 1 f2436_state_r4_1_2_1_1_0 = [f2436_state_r4_1_2_1_1_0_0, f2436_state_r4_1_2_1_1_0_1, f2436_state_r4_1_2_1_1_0_2, f2436_state_r4_1_2_1_1_0_3, f2436_state_r4_1_2_1_1_0_4] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_0 : cutEval 4 f2436_state_r4_1_2_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_0]
  simp [f2436_done_r4_1_2_1_1_0_0, f2436_done_r4_1_2_1_1_0_1, f2436_done_r4_1_2_1_1_0_2, f2436_done_r4_1_2_1_1_0_3, f2436_done_r4_1_2_1_1_0_4]
def f2436_state_r4_1_2_1_1_1 : CutState := ⟨13,[9218,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[]),(false,[]),(false,[]),(false,[140,1036,2060,4108]),(false,[148]),(false,[164]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r4_1_2_1_1_1 : frontier 4 1 f2436_state_r4_1_2_1_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_1 : cutEval 4 f2436_state_r4_1_2_1_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_1]
  rfl
def f2436_state_r4_1_2_1_1_2 : CutState := ⟨13,[9232,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r4_1_2_1_1_2 : frontier 4 1 f2436_state_r4_1_2_1_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_2 : cutEval 4 f2436_state_r4_1_2_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_2]
  rfl
def f2436_state_r4_1_2_1_1_3 : CutState := ⟨13,[9248,8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[1042,8210]),(false,[]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r4_1_2_1_1_3 : frontier 4 1 f2436_state_r4_1_2_1_1_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_3 : cutEval 4 f2436_state_r4_1_2_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_3]
  rfl
def f2436_state_r4_1_2_1_1_4 : CutState := ⟨13,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_1_1_4 : frontier 4 1 f2436_state_r4_1_2_1_1_4 = [] := by decide +kernel
theorem f2436_done_r4_1_2_1_1_4 : cutEval 4 f2436_state_r4_1_2_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1_4]
  rfl
def f2436_state_r4_1_2_1_1 : CutState := ⟨14,[8708,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6145,6148,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[1042,8210]),(false,[1058,8226]),(false,[1090,8258]),(false,[140,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r4_1_2_1_1 : frontier 4 1 f2436_state_r4_1_2_1_1 = [f2436_state_r4_1_2_1_1_0, f2436_state_r4_1_2_1_1_1, f2436_state_r4_1_2_1_1_2, f2436_state_r4_1_2_1_1_3, f2436_state_r4_1_2_1_1_4] := by decide +kernel
theorem f2436_done_r4_1_2_1_1 : cutEval 4 f2436_state_r4_1_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_1_1]
  simp [f2436_done_r4_1_2_1_1_0, f2436_done_r4_1_2_1_1_1, f2436_done_r4_1_2_1_1_2, f2436_done_r4_1_2_1_1_3, f2436_done_r4_1_2_1_1_4]
end ShanDenseSearch
