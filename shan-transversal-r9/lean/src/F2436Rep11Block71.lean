import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_2_2_2_0_0 : CutState := ⟨12,[9218,8705,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,4106]),(false,[146,530,4114]),(false,[162,546,4130]),(false,[578]),(false,[140,1036]),(false,[148,276,8212]),(false,[164,292,8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_2_2_0_0 : frontier 4 4 f2436_state_r11_1_2_2_2_0_0 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_0_0 : cutEval 4 f2436_state_r11_1_2_2_2_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r11_1_2_2_2_0_0]
  rfl
def f2436_state_r11_1_2_2_2_0_1 : CutState := ⟨12,[9220,8705,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[578,1090]),(false,[140]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r11_1_2_2_2_0_1 : frontier 4 3 f2436_state_r11_1_2_2_2_0_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_0_1 : cutEval 4 f2436_state_r11_1_2_2_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r11_1_2_2_2_0_1]
  rfl
def f2436_state_r11_1_2_2_2_0_2 : CutState := ⟨12,[8705,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,1090]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_2_0_2 : frontier 4 1 f2436_state_r11_1_2_2_2_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_0_2 : cutEval 4 f2436_state_r11_1_2_2_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_2_0_2]
  rfl
def f2436_state_r11_1_2_2_2_0 : CutState := ⟨13,[8705,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[578,1090]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_2_0 : frontier 4 1 f2436_state_r11_1_2_2_2_0 = [f2436_state_r11_1_2_2_2_0_0, f2436_state_r11_1_2_2_2_0_1, f2436_state_r11_1_2_2_2_0_2] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_0 : cutEval 4 f2436_state_r11_1_2_2_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_2_0]
  simp [f2436_done_r11_1_2_2_2_0_0, f2436_done_r11_1_2_2_2_0_1, f2436_done_r11_1_2_2_2_0_2]
def f2436_state_r11_1_2_2_2_1 : CutState := ⟨13,[8706,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9220]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,1036]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[2128]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_2_1 : frontier 4 2 f2436_state_r11_1_2_2_2_1 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_1 : cutEval 4 f2436_state_r11_1_2_2_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_1_2_2_2_1]
  rfl
def f2436_state_r11_1_2_2_2_2 : CutState := ⟨13,[8720,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(false,[145,273,1041,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,1036]),(false,[148,276,2068]),(false,[8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[])],1,11⟩
theorem f2436_children_r11_1_2_2_2_2 : frontier 4 5 f2436_state_r11_1_2_2_2_2 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_2 : cutEval 4 f2436_state_r11_1_2_2_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_2_2_2_2]
  rfl
def f2436_state_r11_1_2_2_2_3 : CutState := ⟨13,[8736,4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,1057,2081,4129]),(false,[138,1034,4106]),(false,[530,1042]),(false,[162,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036]),(false,[8212]),(false,[164,292,2084]),(false,[196,324,2116,8260]),(false,[]),(false,[2144])],1,11⟩
theorem f2436_children_r11_1_2_2_2_3 : frontier 4 5 f2436_state_r11_1_2_2_2_3 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_3 : cutEval 4 f2436_state_r11_1_2_2_2_3 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_2_2_2_3]
  rfl
def f2436_state_r11_1_2_2_2_4 : CutState := ⟨13,[4612,2568,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9218,9220]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,530,1042,4114]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,1036]),(false,[148,276,2068,8212]),(false,[164,292,2084,8228]),(false,[196,324,2116,8260]),(false,[2128]),(false,[2144])],2,11⟩
theorem f2436_children_r11_1_2_2_2_4 : frontier 4 1 f2436_state_r11_1_2_2_2_4 = [] := by decide +kernel
theorem f2436_done_r11_1_2_2_2_4 : cutEval 4 f2436_state_r11_1_2_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_2_2_2_4]
  rfl
end ShanDenseSearch
