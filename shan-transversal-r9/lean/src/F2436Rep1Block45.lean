import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block44
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_1_2_3_2_0_2 : CutState := ⟨12,[9217,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[324]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r1_1_2_3_2_0_2 : frontier 4 1 f2436_state_r1_1_2_3_2_0_2 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_0_2 : cutEval 4 f2436_state_r1_1_2_3_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3_2_0_2]
  rfl
def f2436_state_r1_1_2_3_2_0 : CutState := ⟨13,[9217,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[324]),(false,[1104]),(false,[1120])],1,11⟩
theorem f2436_children_r1_1_2_3_2_0 : frontier 4 1 f2436_state_r1_1_2_3_2_0 = [f2436_state_r1_1_2_3_2_0_0, f2436_state_r1_1_2_3_2_0_1, f2436_state_r1_1_2_3_2_0_2] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_0 : cutEval 4 f2436_state_r1_1_2_3_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3_2_0]
  simp [f2436_done_r1_1_2_3_2_0_0, f2436_done_r1_1_2_3_2_0_1, f2436_done_r1_1_2_3_2_0_2]
def f2436_state_r1_1_2_3_2_1 : CutState := ⟨13,[9218,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[530]),(false,[546]),(false,[578]),(false,[140,1036,2060]),(false,[148,276]),(false,[164,292]),(false,[196,324]),(false,[208,1104]),(false,[224,1120])],1,11⟩
theorem f2436_children_r1_1_2_3_2_1 : frontier 4 4 f2436_state_r1_1_2_3_2_1 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_1 : cutEval 4 f2436_state_r1_1_2_3_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_1_2_3_2_1]
  rfl
def f2436_state_r1_1_2_3_2_2 : CutState := ⟨13,[9232,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,529,2065,4113]),(false,[289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[292]),(false,[324,2116,4164]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r1_1_2_3_2_2 : frontier 4 5 f2436_state_r1_1_2_3_2_2 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_2 : cutEval 4 f2436_state_r1_1_2_3_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_1_2_3_2_2]
  rfl
def f2436_state_r1_1_2_3_2_3 : CutState := ⟨13,[9248,8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256]),(false,[273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[324,2116,4164]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r1_1_2_3_2_3 : frontier 4 5 f2436_state_r1_1_2_3_2_3 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_3 : cutEval 4 f2436_state_r1_1_2_3_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_1_2_3_2_3]
  rfl
def f2436_state_r1_1_2_3_2_4 : CutState := ⟨13,[8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_1_2_3_2_4 : frontier 4 1 f2436_state_r1_1_2_3_2_4 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_2_4 : cutEval 4 f2436_state_r1_1_2_3_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3_2_4]
  rfl
def f2436_state_r1_1_2_3_2 : CutState := ⟨14,[8708,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[10241,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[196,324,2116,4164]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r1_1_2_3_2 : frontier 4 1 f2436_state_r1_1_2_3_2 = [f2436_state_r1_1_2_3_2_0, f2436_state_r1_1_2_3_2_1, f2436_state_r1_1_2_3_2_2, f2436_state_r1_1_2_3_2_3, f2436_state_r1_1_2_3_2_4] := by decide +kernel
theorem f2436_done_r1_1_2_3_2 : cutEval 4 f2436_state_r1_1_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_1_2_3_2]
  simp [f2436_done_r1_1_2_3_2_0, f2436_done_r1_1_2_3_2_1, f2436_done_r1_1_2_3_2_2, f2436_done_r1_1_2_3_2_3, f2436_done_r1_1_2_3_2_4]
def f2436_state_r1_1_2_3_3 : CutState := ⟨14,[8720,4616,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[10241,10244,10272]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,2060]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[])],2,11⟩
theorem f2436_children_r1_1_2_3_3 : frontier 4 3 f2436_state_r1_1_2_3_3 = [] := by decide +kernel
theorem f2436_done_r1_1_2_3_3 : cutEval 4 f2436_state_r1_1_2_3_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_1_2_3_3]
  rfl
end ShanDenseSearch
