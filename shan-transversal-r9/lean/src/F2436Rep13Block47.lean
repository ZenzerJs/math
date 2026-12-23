import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block45
import F2436Rep13Block46
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_2_1_2_3 : CutState := ⟨13,[9232,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,273,529,2065,4113]),(false,[289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[546]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,4116]),(false,[292,8228]),(false,[324,4164,8260]),(false,[208]),(false,[1120])],1,11⟩
theorem f2436_children_r13_1_2_1_2_3 : frontier 4 4 f2436_state_r13_1_2_1_2_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_2_3 : cutEval 4 f2436_state_r13_1_2_1_2_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_1_2_1_2_3]
  rfl
def f2436_state_r13_1_2_1_2_4 : CutState := ⟨13,[9248,4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[530]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[276,8212]),(false,[164,292,4132]),(false,[324,4164,8260]),(false,[1104]),(false,[224])],1,11⟩
theorem f2436_children_r13_1_2_1_2_4 : frontier 4 4 f2436_state_r13_1_2_1_2_4 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_2_4 : cutEval 4 f2436_state_r13_1_2_1_2_4 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_1_2_1_2_4]
  rfl
def f2436_state_r13_1_2_1_2_5 : CutState := ⟨13,[4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r13_1_2_1_2_5 : frontier 4 1 f2436_state_r13_1_2_1_2_5 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_2_5 : cutEval 4 f2436_state_r13_1_2_1_2_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_2_5]
  rfl
def f2436_state_r13_1_2_1_2 : CutState := ⟨14,[4616,2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,1104]),(false,[224,1120])],2,11⟩
theorem f2436_children_r13_1_2_1_2 : frontier 4 1 f2436_state_r13_1_2_1_2 = [f2436_state_r13_1_2_1_2_0, f2436_state_r13_1_2_1_2_1, f2436_state_r13_1_2_1_2_2, f2436_state_r13_1_2_1_2_3, f2436_state_r13_1_2_1_2_4, f2436_state_r13_1_2_1_2_5] := by decide +kernel
theorem f2436_done_r13_1_2_1_2 : cutEval 4 f2436_state_r13_1_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_2]
  simp [f2436_done_r13_1_2_1_2_0, f2436_done_r13_1_2_1_2_1, f2436_done_r13_1_2_1_2_2, f2436_done_r13_1_2_1_2_3, f2436_done_r13_1_2_1_2_4, f2436_done_r13_1_2_1_2_5]
def f2436_state_r13_1_2_1_3 : CutState := ⟨14,[2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r13_1_2_1_3 : frontier 4 1 f2436_state_r13_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_1_3 : cutEval 4 f2436_state_r13_1_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1_3]
  rfl
def f2436_state_r13_1_2_1 : CutState := ⟨15,[2564,8456,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4610,4616]),(true,[9217,9218,9220,9232,9248]),(true,[6145,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,522,1034,4106]),(false,[530,4114]),(false,[546,4130]),(false,[578,4162]),(false,[140,1036,4108]),(false,[148,276,4116,8212]),(false,[164,292,4132,8228]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r13_1_2_1 : frontier 4 1 f2436_state_r13_1_2_1 = [f2436_state_r13_1_2_1_0, f2436_state_r13_1_2_1_1, f2436_state_r13_1_2_1_2, f2436_state_r13_1_2_1_3] := by decide +kernel
theorem f2436_done_r13_1_2_1 : cutEval 4 f2436_state_r13_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_1]
  simp [f2436_done_r13_1_2_1_0, f2436_done_r13_1_2_1_1, f2436_done_r13_1_2_1_2, f2436_done_r13_1_2_1_3]
def f2436_state_r13_1_2_2_0 : CutState := ⟨14,[4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(true,[6148,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r13_1_2_2_0 : frontier 4 3 f2436_state_r13_1_2_2_0 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_0 : cutEval 4 f2436_state_r13_1_2_2_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_2_0]
  rfl
def f2436_state_r13_1_2_2_1_0 : CutState := ⟨13,[9217,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(false,[145,273,529,2065,4113]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r13_1_2_2_1_0 : frontier 4 5 f2436_state_r13_1_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_0 : cutEval 4 f2436_state_r13_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_1_2_2_1_0]
  rfl
end ShanDenseSearch
