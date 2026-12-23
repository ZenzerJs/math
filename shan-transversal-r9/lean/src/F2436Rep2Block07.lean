import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block06
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_0_3_0_1 : CutState := ⟨12,[10244,6160,9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[274]),(false,[]),(false,[2114]),(false,[140,524,1036,4108]),(false,[148,276,532]),(false,[164,292]),(false,[196,4164]),(false,[208,336]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_2_0_3_0_1 : frontier 4 4 f2436_state_r2_0_2_0_3_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_0_1 : cutEval 4 f2436_state_r2_0_2_0_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_3_0_1]
  rfl
def f2436_state_r2_0_2_0_3_0_2 : CutState := ⟨12,[10272,6160,9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057]),(false,[138,522,1034,2058,4106]),(false,[274]),(false,[162,290]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[276]),(false,[164,292]),(false,[196,2116,4164]),(false,[336]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_2_0_3_0_2 : frontier 4 4 f2436_state_r2_0_2_0_3_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_0_2 : cutEval 4 f2436_state_r2_0_2_0_3_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_3_0_2]
  rfl
def f2436_state_r2_0_2_0_3_0_3 : CutState := ⟨12,[6160,9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530]),(false,[162,290]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532]),(false,[164,292]),(false,[196,2116,4164]),(false,[208,336]),(false,[352])],1,11⟩
theorem f2436_children_r2_0_2_0_3_0_3 : frontier 4 1 f2436_state_r2_0_2_0_3_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_0_3 : cutEval 4 f2436_state_r2_0_2_0_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_3_0_3]
  rfl
def f2436_state_r2_0_2_0_3_0 : CutState := ⟨13,[6160,9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530]),(false,[162,290]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532]),(false,[164,292]),(false,[196,2116,4164]),(false,[208,336]),(false,[352])],1,11⟩
theorem f2436_children_r2_0_2_0_3_0 : frontier 4 1 f2436_state_r2_0_2_0_3_0 = [f2436_state_r2_0_2_0_3_0_0, f2436_state_r2_0_2_0_3_0_1, f2436_state_r2_0_2_0_3_0_2, f2436_state_r2_0_2_0_3_0_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_0 : cutEval 4 f2436_state_r2_0_2_0_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_3_0]
  simp [f2436_done_r2_0_2_0_3_0_0, f2436_done_r2_0_2_0_3_0_1, f2436_done_r2_0_2_0_3_0_2, f2436_done_r2_0_2_0_3_0_3]
def f2436_state_r2_0_2_0_3_1 : CutState := ⟨13,[9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,1060,8228]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_3_1 : frontier 4 1 f2436_state_r2_0_2_0_3_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_1 : cutEval 4 f2436_state_r2_0_2_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_3_1]
  rfl
def f2436_state_r2_0_2_0_3 : CutState := ⟨14,[9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10242,10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,1058,8226]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,1060,8228]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_3 : frontier 4 1 f2436_state_r2_0_2_0_3 = [f2436_state_r2_0_2_0_3_0, f2436_state_r2_0_2_0_3_1] := by decide +kernel
theorem f2436_done_r2_0_2_0_3 : cutEval 4 f2436_state_r2_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_3]
  simp [f2436_done_r2_0_2_0_3_0, f2436_done_r2_0_2_0_3_1]
def f2436_state_r2_0_2_0_4_0_0 : CutState := ⟨12,[10242,6176,9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,4106]),(false,[146,274]),(false,[162,290,546]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[292]),(false,[2116]),(false,[336]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_0_2_0_4_0_0 : frontier 4 4 f2436_state_r2_0_2_0_4_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_0_0 : cutEval 4 f2436_state_r2_0_2_0_4_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_4_0_0]
  rfl
def f2436_state_r2_0_2_0_4_0_1 : CutState := ⟨12,[10244,6176,9248,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,522,1034,2058,4106]),(false,[]),(false,[290]),(false,[2114]),(false,[140,524,1036,4108]),(false,[148,276]),(false,[164,292,548]),(false,[196,4164]),(false,[336]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_0_2_0_4_0_1 : frontier 4 4 f2436_state_r2_0_2_0_4_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_4_0_1 : cutEval 4 f2436_state_r2_0_2_0_4_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_4_0_1]
  rfl
end ShanDenseSearch
