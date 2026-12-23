import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block35
import F2436Rep2Block36
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_1_2_1_2_1_2_5 : CutState := ⟨11,[4113,10272,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057]),(false,[138]),(false,[8210]),(false,[162,1058]),(false,[194,8258]),(false,[140,524]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[336]),(false,[352])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_2_5 : frontier 4 3 f2436_state_r2_1_2_1_2_1_2_5 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_2_5 : cutEval 4 f2436_state_r2_1_2_1_2_1_2_5 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_2_1_2_5]
  rfl
def f2436_state_r2_1_2_1_2_1_2_6 : CutState := ⟨11,[8209,10272,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,4129]),(false,[138,1034]),(false,[]),(false,[162]),(false,[194,8258]),(false,[140,524]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[224])],0,10⟩
theorem f2436_children_r2_1_2_1_2_1_2_6 : frontier 4 3 f2436_state_r2_1_2_1_2_1_2_6 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_2_6 : cutEval 4 f2436_state_r2_1_2_1_2_1_2_6 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_1_2_1_2_1_2_6]
  rfl
def f2436_state_r2_1_2_1_2_1_2_7 : CutState := ⟨11,[10272,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,524]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_1_2_1_2_1_2_7 : frontier 4 1 f2436_state_r2_1_2_1_2_1_2_7 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_2_7 : cutEval 4 f2436_state_r2_1_2_1_2_1_2_7 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_1_2_7]
  rfl
def f2436_state_r2_1_2_1_2_1_2 : CutState := ⟨12,[10272,6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[194,1090,8258]),(false,[140,524]),(false,[2068]),(false,[164,4132]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_1_2_1_2_1_2 : frontier 4 1 f2436_state_r2_1_2_1_2_1_2 = [f2436_state_r2_1_2_1_2_1_2_0, f2436_state_r2_1_2_1_2_1_2_1, f2436_state_r2_1_2_1_2_1_2_2, f2436_state_r2_1_2_1_2_1_2_3, f2436_state_r2_1_2_1_2_1_2_4, f2436_state_r2_1_2_1_2_1_2_5, f2436_state_r2_1_2_1_2_1_2_6, f2436_state_r2_1_2_1_2_1_2_7] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_2 : cutEval 4 f2436_state_r2_1_2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_1_2]
  simp [f2436_done_r2_1_2_1_2_1_2_0, f2436_done_r2_1_2_1_2_1_2_1, f2436_done_r2_1_2_1_2_1_2_2, f2436_done_r2_1_2_1_2_1_2_3, f2436_done_r2_1_2_1_2_1_2_4, f2436_done_r2_1_2_1_2_1_2_5, f2436_done_r2_1_2_1_2_1_2_6, f2436_done_r2_1_2_1_2_1_2_7]
def f2436_state_r2_1_2_1_2_1_3 : CutState := ⟨12,[6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_1_2_1_3 : frontier 4 1 f2436_state_r2_1_2_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1_3 : cutEval 4 f2436_state_r2_1_2_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_1_3]
  rfl
def f2436_state_r2_1_2_1_2_1 : CutState := ⟨13,[6152,9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_1_2_1_2_1 : frontier 4 1 f2436_state_r2_1_2_1_2_1 = [f2436_state_r2_1_2_1_2_1_0, f2436_state_r2_1_2_1_2_1_1, f2436_state_r2_1_2_1_2_1_2, f2436_state_r2_1_2_1_2_1_3] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_1 : cutEval 4 f2436_state_r2_1_2_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_1]
  simp [f2436_done_r2_1_2_1_2_1_0, f2436_done_r2_1_2_1_2_1_1, f2436_done_r2_1_2_1_2_1_2, f2436_done_r2_1_2_1_2_1_3]
def f2436_state_r2_1_2_1_2_2 : CutState := ⟨13,[9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_1_2_2 : frontier 4 1 f2436_state_r2_1_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r2_1_2_1_2_2 : cutEval 4 f2436_state_r2_1_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2_2]
  rfl
def f2436_state_r2_1_2_1_2 : CutState := ⟨14,[9220,4610,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,524,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_1_2_1_2 : frontier 4 1 f2436_state_r2_1_2_1_2 = [f2436_state_r2_1_2_1_2_0, f2436_state_r2_1_2_1_2_1, f2436_state_r2_1_2_1_2_2] := by decide +kernel
theorem f2436_done_r2_1_2_1_2 : cutEval 4 f2436_state_r2_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_1_2_1_2]
  simp [f2436_done_r2_1_2_1_2_0, f2436_done_r2_1_2_1_2_1, f2436_done_r2_1_2_1_2_2]
end ShanDenseSearch
