import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block66
import F2436Rep11Block67
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_2_0_1_3 : CutState := ⟨12,[9248,8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,2081]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546]),(false,[578,1090]),(false,[1036,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_2_0_1_3 : frontier 4 1 f2436_state_r11_1_2_2_0_1_3 = [f2436_state_r11_1_2_2_0_1_3_0, f2436_state_r11_1_2_2_0_1_3_1, f2436_state_r11_1_2_2_0_1_3_2, f2436_state_r11_1_2_2_0_1_3_3, f2436_state_r11_1_2_2_0_1_3_4, f2436_state_r11_1_2_2_0_1_3_5] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_3 : cutEval 4 f2436_state_r11_1_2_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1_3]
  simp [f2436_done_r11_1_2_2_0_1_3_0, f2436_done_r11_1_2_2_0_1_3_1, f2436_done_r11_1_2_2_0_1_3_2, f2436_done_r11_1_2_2_0_1_3_3, f2436_done_r11_1_2_2_0_1_3_4, f2436_done_r11_1_2_2_0_1_3_5]
def f2436_state_r11_1_2_2_0_1_4 : CutState := ⟨12,[8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_0_1_4 : frontier 4 1 f2436_state_r11_1_2_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1_4 : cutEval 4 f2436_state_r11_1_2_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1_4]
  rfl
def f2436_state_r11_1_2_2_0_1 : CutState := ⟨13,[8708,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_0_1 : frontier 4 1 f2436_state_r11_1_2_2_0_1 = [f2436_state_r11_1_2_2_0_1_0, f2436_state_r11_1_2_2_0_1_1, f2436_state_r11_1_2_2_0_1_2, f2436_state_r11_1_2_2_0_1_3, f2436_state_r11_1_2_2_0_1_4] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_1 : cutEval 4 f2436_state_r11_1_2_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_1]
  simp [f2436_done_r11_1_2_2_0_1_0, f2436_done_r11_1_2_2_0_1_1, f2436_done_r11_1_2_2_0_1_2, f2436_done_r11_1_2_2_0_1_3, f2436_done_r11_1_2_2_0_1_4]
def f2436_state_r11_1_2_2_0_2 : CutState := ⟨13,[8720,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162]),(false,[140,1036,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r11_1_2_2_0_2 : frontier 4 2 f2436_state_r11_1_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_2 : cutEval 4 f2436_state_r11_1_2_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_1_2_2_0_2]
  rfl
def f2436_state_r11_1_2_2_0_3 : CutState := ⟨13,[8736,4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081]),(false,[138,1034,4106]),(false,[530,1042,8210]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036,4108]),(false,[8212]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_0_3 : frontier 4 2 f2436_state_r11_1_2_2_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_3 : cutEval 4 f2436_state_r11_1_2_2_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_1_2_2_0_3]
  rfl
def f2436_state_r11_1_2_2_0_4 : CutState := ⟨13,[4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r11_1_2_2_0_4 : frontier 4 1 f2436_state_r11_1_2_2_0_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_0_4 : cutEval 4 f2436_state_r11_1_2_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0_4]
  rfl
def f2436_state_r11_1_2_2_0 : CutState := ⟨14,[4609,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720,8736]),(true,[9217,9218,9232,9248]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114,8210]),(false,[162,546,1058,4130,8226]),(false,[194,578,1090,4162]),(false,[140,1036,4108]),(false,[148,276,2068,4116,8212]),(false,[164,292,2084,4132,8228]),(false,[2116,4164]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r11_1_2_2_0 : frontier 4 1 f2436_state_r11_1_2_2_0 = [f2436_state_r11_1_2_2_0_0, f2436_state_r11_1_2_2_0_1, f2436_state_r11_1_2_2_0_2, f2436_state_r11_1_2_2_0_3, f2436_state_r11_1_2_2_0_4] := by decide +kernel
theorem f2436_done_r11_1_2_2_0 : cutEval 4 f2436_state_r11_1_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_0]
  simp [f2436_done_r11_1_2_2_0_0, f2436_done_r11_1_2_2_0_1, f2436_done_r11_1_2_2_0_2, f2436_done_r11_1_2_2_0_3, f2436_done_r11_1_2_2_0_4]
def f2436_state_r11_1_2_2_1_0 : CutState := ⟨13,[8705,4610,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220,9232,9248]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[1090,8258]),(false,[140,1036,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_1_0 : frontier 4 3 f2436_state_r11_1_2_2_1_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_1_0 : cutEval 4 f2436_state_r11_1_2_2_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_2_1_0]
  rfl
end ShanDenseSearch
