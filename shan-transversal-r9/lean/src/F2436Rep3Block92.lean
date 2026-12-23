import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block91
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_2_3_2_0 : CutState := ⟨13,[6145,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529,1041,8209]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_1_2_3_2_0 : frontier 4 1 f2436_state_r3_1_2_3_2_0 = [f2436_state_r3_1_2_3_2_0_0, f2436_state_r3_1_2_3_2_0_1, f2436_state_r3_1_2_3_2_0_2] := by decide +kernel
theorem f2436_done_r3_1_2_3_2_0 : cutEval 4 f2436_state_r3_1_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_3_2_0]
  simp [f2436_done_r3_1_2_3_2_0_0, f2436_done_r3_1_2_3_2_0_1, f2436_done_r3_1_2_3_2_0_2]
def f2436_state_r3_1_2_3_2_1 : CutState := ⟨13,[6148,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530]),(false,[546]),(false,[578]),(false,[140,1036]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_1_2_3_2_1 : frontier 4 4 f2436_state_r3_1_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_2_1 : cutEval 4 f2436_state_r3_1_2_3_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_3_2_1]
  rfl
def f2436_state_r3_1_2_3_2_2 : CutState := ⟨13,[6160,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,529,1041,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_1_2_3_2_2 : frontier 4 4 f2436_state_r3_1_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_2_2 : cutEval 4 f2436_state_r3_1_2_3_2_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_3_2_2]
  rfl
def f2436_state_r3_1_2_3_2_3 : CutState := ⟨13,[6176,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,8225]),(false,[138,1034]),(false,[530]),(false,[546,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292]),(false,[196,324,2116,4164]),(false,[]),(false,[224,1120])],1,11⟩
theorem f2436_children_r3_1_2_3_2_3 : frontier 4 4 f2436_state_r3_1_2_3_2_3 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_2_3 : cutEval 4 f2436_state_r3_1_2_3_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_3_2_3]
  rfl
def f2436_state_r3_1_2_3_2_4 : CutState := ⟨13,[8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_1_2_3_2_4 : frontier 4 1 f2436_state_r3_1_2_3_2_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_2_4 : cutEval 4 f2436_state_r3_1_2_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_3_2_4]
  rfl
def f2436_state_r3_1_2_3_2 : CutState := ⟨14,[8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_1_2_3_2 : frontier 4 1 f2436_state_r3_1_2_3_2 = [f2436_state_r3_1_2_3_2_0, f2436_state_r3_1_2_3_2_1, f2436_state_r3_1_2_3_2_2, f2436_state_r3_1_2_3_2_3, f2436_state_r3_1_2_3_2_4] := by decide +kernel
theorem f2436_done_r3_1_2_3_2 : cutEval 4 f2436_state_r3_1_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_3_2]
  simp [f2436_done_r3_1_2_3_2_0, f2436_done_r3_1_2_3_2_1, f2436_done_r3_1_2_3_2_2, f2436_done_r3_1_2_3_2_3, f2436_done_r3_1_2_3_2_4]
def f2436_state_r3_1_2_3_3 : CutState := ⟨14,[8720,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r3_1_2_3_3 : frontier 4 3 f2436_state_r3_1_2_3_3 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_3 : cutEval 4 f2436_state_r3_1_2_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_2_3_3]
  rfl
def f2436_state_r3_1_2_3_4 : CutState := ⟨14,[8736,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[8212]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[]),(false,[224,1120])],2,11⟩
theorem f2436_children_r3_1_2_3_4 : frontier 4 3 f2436_state_r3_1_2_3_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_3_4 : cutEval 4 f2436_state_r3_1_2_3_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_2_3_4]
  rfl
end ShanDenseSearch
