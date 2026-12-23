import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_2_2_1_1 : CutState := ⟨13,[9218,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138]),(false,[146]),(false,[162]),(false,[194]),(false,[140,1036,4108]),(false,[148]),(false,[164]),(false,[196]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r13_1_2_2_1_1 : frontier 4 1 f2436_state_r13_1_2_2_1_1 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_1 : cutEval 4 f2436_state_r13_1_2_2_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_1_1]
  rfl
def f2436_state_r13_1_2_2_1_2 : CutState := ⟨13,[9220,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r13_1_2_2_1_2 : frontier 4 3 f2436_state_r13_1_2_2_1_2 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_2 : cutEval 4 f2436_state_r13_1_2_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_1_2_2_1_2]
  rfl
def f2436_state_r13_1_2_2_1_3 : CutState := ⟨13,[9232,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[]),(false,[196,2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r13_1_2_2_1_3 : frontier 4 1 f2436_state_r13_1_2_2_1_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_3 : cutEval 4 f2436_state_r13_1_2_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_1_3]
  rfl
def f2436_state_r13_1_2_2_1_4 : CutState := ⟨13,[9248,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r13_1_2_2_1_4 : frontier 4 1 f2436_state_r13_1_2_2_1_4 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_4 : cutEval 4 f2436_state_r13_1_2_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_1_4]
  rfl
def f2436_state_r13_1_2_2_1_5 : CutState := ⟨13,[4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r13_1_2_2_1_5 : frontier 4 1 f2436_state_r13_1_2_2_1_5 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_1_5 : cutEval 4 f2436_state_r13_1_2_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_1_5]
  rfl
def f2436_state_r13_1_2_2_1 : CutState := ⟨14,[4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[194,1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[196,2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r13_1_2_2_1 : frontier 4 1 f2436_state_r13_1_2_2_1 = [f2436_state_r13_1_2_2_1_0, f2436_state_r13_1_2_2_1_1, f2436_state_r13_1_2_2_1_2, f2436_state_r13_1_2_2_1_3, f2436_state_r13_1_2_2_1_4, f2436_state_r13_1_2_2_1_5] := by decide +kernel
theorem f2436_done_r13_1_2_2_1 : cutEval 4 f2436_state_r13_1_2_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_1]
  simp [f2436_done_r13_1_2_2_1_0, f2436_done_r13_1_2_2_1_1, f2436_done_r13_1_2_2_1_2, f2436_done_r13_1_2_2_1_3, f2436_done_r13_1_2_2_1_4, f2436_done_r13_1_2_2_1_5]
def f2436_state_r13_1_2_2_2 : CutState := ⟨14,[4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(true,[6145,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r13_1_2_2_2 : frontier 4 2 f2436_state_r13_1_2_2_2 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_2 : cutEval 4 f2436_state_r13_1_2_2_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r13_1_2_2_2]
  rfl
def f2436_state_r13_1_2_2_3 : CutState := ⟨14,[2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162,8258]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[2144])],3,11⟩
theorem f2436_children_r13_1_2_2_3 : frontier 4 1 f2436_state_r13_1_2_2_3 = [] := by decide +kernel
theorem f2436_done_r13_1_2_2_3 : cutEval 4 f2436_state_r13_1_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_2_2_3]
  rfl
end ShanDenseSearch
