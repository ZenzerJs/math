import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block03
import F2436Rep2Block05
import F2436Rep2Block06
import F2436Rep2Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_0_4_0_2 : CutState := ⟨12,[10256,6176,9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274]),(false,[290]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276]),(false,[292]),(false,[196,2116,4164]),(false,[336]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_2_0_4_0_2 : frontier 4 4 f2436_state_r2_0_2_0_4_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_0_2 : cutEval 4 f2436_state_r2_0_2_0_4_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_4_0_2]
  rfl
def f2436_state_r2_0_2_0_4_0_3 : CutState := ⟨12,[6176,9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274]),(false,[162,290,546]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276]),(false,[164,292,548]),(false,[196,2116,4164]),(false,[336]),(false,[224,352])],1,11⟩
theorem f2436_children_r2_0_2_0_4_0_3 : frontier 4 1 f2436_state_r2_0_2_0_4_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_0_3 : cutEval 4 f2436_state_r2_0_2_0_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_4_0_3]
  rfl
def f2436_state_r2_0_2_0_4_0 : CutState := ⟨13,[6176,9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274]),(false,[162,290,546]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276]),(false,[164,292,548]),(false,[196,2116,4164]),(false,[336]),(false,[224,352])],1,11⟩
theorem f2436_children_r2_0_2_0_4_0 : frontier 4 1 f2436_state_r2_0_2_0_4_0 = [f2436_state_r2_0_2_0_4_0_0, f2436_state_r2_0_2_0_4_0_1, f2436_state_r2_0_2_0_4_0_2, f2436_state_r2_0_2_0_4_0_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_0 : cutEval 4 f2436_state_r2_0_2_0_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_4_0]
  simp [f2436_done_r2_0_2_0_4_0_0, f2436_done_r2_0_2_0_4_0_1, f2436_done_r2_0_2_0_4_0_2, f2436_done_r2_0_2_0_4_0_3]
def f2436_state_r2_0_2_0_4_1 : CutState := ⟨13,[9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r2_0_2_0_4_1 : frontier 4 1 f2436_state_r2_0_2_0_4_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_1 : cutEval 4 f2436_state_r2_0_2_0_4_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_4_1]
  rfl
def f2436_state_r2_0_2_0_4 : CutState := ⟨14,[9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6176]),(true,[10242,10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],2,11⟩
theorem f2436_children_r2_0_2_0_4 : frontier 4 1 f2436_state_r2_0_2_0_4 = [f2436_state_r2_0_2_0_4_0, f2436_state_r2_0_2_0_4_1] := by decide +kernel
theorem f2436_done_r2_0_2_0_4 : cutEval 4 f2436_state_r2_0_2_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_4]
  simp [f2436_done_r2_0_2_0_4_0, f2436_done_r2_0_2_0_4_1]
def f2436_state_r2_0_2_0_5 : CutState := ⟨14,[4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_0_2_0_5 : frontier 4 1 f2436_state_r2_0_2_0_5 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_5 : cutEval 4 f2436_state_r2_0_2_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_5]
  rfl
def f2436_state_r2_0_2_0 : CutState := ⟨15,[4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r2_0_2_0 : frontier 4 1 f2436_state_r2_0_2_0 = [f2436_state_r2_0_2_0_0, f2436_state_r2_0_2_0_1, f2436_state_r2_0_2_0_2, f2436_state_r2_0_2_0_3, f2436_state_r2_0_2_0_4, f2436_state_r2_0_2_0_5] := by decide +kernel
theorem f2436_done_r2_0_2_0 : cutEval 4 f2436_state_r2_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0]
  simp [f2436_done_r2_0_2_0_0, f2436_done_r2_0_2_0_1, f2436_done_r2_0_2_0_2, f2436_done_r2_0_2_0_3, f2436_done_r2_0_2_0_4, f2436_done_r2_0_2_0_5]
def f2436_state_r2_0_2_1_0_0_0 : CutState := ⟨12,[10242,6152,9217,4610,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,529,4113]),(false,[161,545,4129]),(false,[138,1034]),(false,[146,274,1042]),(false,[162,290,1058]),(false,[194,322]),(false,[140,524,1036]),(false,[2068]),(false,[2084]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_1_0_0_0 : frontier 4 4 f2436_state_r2_0_2_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_1_0_0_0 : cutEval 4 f2436_state_r2_0_2_1_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_1_0_0_0]
  rfl
end ShanDenseSearch
