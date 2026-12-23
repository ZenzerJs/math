import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block79
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_2_3_4 : CutState := ⟨13,[8720,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[])],2,11⟩
theorem f2436_children_r7_1_2_2_3_4 : frontier 4 1 f2436_state_r7_1_2_2_3_4 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_3_4 : cutEval 4 f2436_state_r7_1_2_2_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_3_4]
  rfl
def f2436_state_r7_1_2_2_3 : CutState := ⟨14,[8720,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9248]),(true,[6145,6148,6160,6176]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[])],2,11⟩
theorem f2436_children_r7_1_2_2_3 : frontier 4 1 f2436_state_r7_1_2_2_3 = [f2436_state_r7_1_2_2_3_0, f2436_state_r7_1_2_2_3_1, f2436_state_r7_1_2_2_3_2, f2436_state_r7_1_2_2_3_3, f2436_state_r7_1_2_2_3_4] := by decide +kernel
theorem f2436_done_r7_1_2_2_3 : cutEval 4 f2436_state_r7_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_3]
  simp [f2436_done_r7_1_2_2_3_0, f2436_done_r7_1_2_2_3_1, f2436_done_r7_1_2_2_3_2, f2436_done_r7_1_2_2_3_3, f2436_done_r7_1_2_2_3_4]
def f2436_state_r7_1_2_2_4_0_0 : CutState := ⟨12,[6145,9217,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[324]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_2_4_0_0 : frontier 4 4 f2436_state_r7_1_2_2_4_0_0 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_0_0 : cutEval 4 f2436_state_r7_1_2_2_4_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_2_4_0_0]
  rfl
def f2436_state_r7_1_2_2_4_0_1 : CutState := ⟨12,[6160,9217,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,2081,4129]),(false,[138,1034,4106]),(false,[530,8210]),(false,[162,4130]),(false,[194,578,1090,8258]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[324,8260]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r7_1_2_2_4_0_1 : frontier 4 4 f2436_state_r7_1_2_2_4_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_0_1 : cutEval 4 f2436_state_r7_1_2_2_4_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_2_4_0_1]
  rfl
def f2436_state_r7_1_2_2_4_0_2 : CutState := ⟨12,[6176,9217,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289]),(false,[138,1034,4106]),(false,[530]),(false,[162,1058]),(false,[194,578,1090,8258]),(false,[140,1036,4108]),(false,[]),(false,[164,292]),(false,[324,8260]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_2_4_0_2 : frontier 4 1 f2436_state_r7_1_2_2_4_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_0_2 : cutEval 4 f2436_state_r7_1_2_2_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_4_0_2]
  rfl
def f2436_state_r7_1_2_2_4_0_3 : CutState := ⟨12,[9217,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,8258]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[324,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_2_4_0_3 : frontier 4 1 f2436_state_r7_1_2_2_4_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_0_3 : cutEval 4 f2436_state_r7_1_2_2_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_4_0_3]
  rfl
def f2436_state_r7_1_2_2_4_0 : CutState := ⟨13,[9217,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160,6176]),(false,[145,273,529,2065,4113]),(false,[161,289,2081,4129]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,8258]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[324,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_2_4_0 : frontier 4 1 f2436_state_r7_1_2_2_4_0 = [f2436_state_r7_1_2_2_4_0_0, f2436_state_r7_1_2_2_4_0_1, f2436_state_r7_1_2_2_4_0_2, f2436_state_r7_1_2_2_4_0_3] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_0 : cutEval 4 f2436_state_r7_1_2_2_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_4_0]
  simp [f2436_done_r7_1_2_2_4_0_0, f2436_done_r7_1_2_2_4_0_1, f2436_done_r7_1_2_2_4_0_2, f2436_done_r7_1_2_2_4_0_3]
def f2436_state_r7_1_2_2_4_1 : CutState := ⟨13,[9218,8736,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,4106]),(false,[530]),(false,[162,4130]),(false,[194,578,4162]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292]),(false,[196,324,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r7_1_2_2_4_1 : frontier 4 1 f2436_state_r7_1_2_2_4_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_2_4_1 : cutEval 4 f2436_state_r7_1_2_2_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_2_4_1]
  rfl
end ShanDenseSearch
