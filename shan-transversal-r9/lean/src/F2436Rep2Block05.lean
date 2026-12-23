import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block03
import F2436Rep2Block04
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_0_1_1 : CutState := ⟨13,[6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_0_1_1 : frontier 4 1 f2436_state_r2_0_2_0_1_1 = [f2436_state_r2_0_2_0_1_1_0, f2436_state_r2_0_2_0_1_1_1, f2436_state_r2_0_2_0_1_1_2, f2436_state_r2_0_2_0_1_1_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1 : cutEval 4 f2436_state_r2_0_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1_1]
  simp [f2436_done_r2_0_2_0_1_1_0, f2436_done_r2_0_2_0_1_1_1, f2436_done_r2_0_2_0_1_1_2, f2436_done_r2_0_2_0_1_1_3]
def f2436_state_r2_0_2_0_1_2 : CutState := ⟨13,[9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_1_2 : frontier 4 1 f2436_state_r2_0_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_2 : cutEval 4 f2436_state_r2_0_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1_2]
  rfl
def f2436_state_r2_0_2_0_1 : CutState := ⟨14,[9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,2058,4106]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_1 : frontier 4 1 f2436_state_r2_0_2_0_1 = [f2436_state_r2_0_2_0_1_0, f2436_state_r2_0_2_0_1_1, f2436_state_r2_0_2_0_1_2] := by decide +kernel
theorem f2436_done_r2_0_2_0_1 : cutEval 4 f2436_state_r2_0_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1]
  simp [f2436_done_r2_0_2_0_1_0, f2436_done_r2_0_2_0_1_1, f2436_done_r2_0_2_0_1_2]
def f2436_state_r2_0_2_0_2_0 : CutState := ⟨13,[6148,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274]),(false,[162,290]),(false,[]),(false,[140,524]),(false,[148,276,532]),(false,[164,292,548]),(false,[196]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r2_0_2_0_2_0 : frontier 4 2 f2436_state_r2_0_2_0_2_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_0 : cutEval 4 f2436_state_r2_0_2_0_2_0 = false := by
  rw [← frontier_correct 4 2, f2436_children_r2_0_2_0_2_0]
  rfl
def f2436_state_r2_0_2_0_2_1_0_0 : CutState := ⟨11,[145,10242,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,522,1034]),(false,[274,530,1042]),(false,[162,1058]),(false,[]),(false,[140]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[336,2128]),(false,[224,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_2_1_0_0 : frontier 4 3 f2436_state_r2_0_2_0_2_1_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_0_0 : cutEval 4 f2436_state_r2_0_2_0_2_1_0_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_2_0_2_1_0_0]
  rfl
def f2436_state_r2_0_2_0_2_1_0_1 : CutState := ⟨11,[1041,10242,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522,1034]),(false,[146,274,530]),(false,[162,290,546,1058]),(false,[]),(false,[140,524]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_2_1_0_1 : frontier 4 3 f2436_state_r2_0_2_0_2_1_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_0_1 : cutEval 4 f2436_state_r2_0_2_0_2_1_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_2_0_2_1_0_1]
  rfl
def f2436_state_r2_0_2_0_2_1_0_2 : CutState := ⟨11,[8209,10242,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522,1034]),(false,[146,274,530,1042]),(false,[162,290,546]),(false,[]),(false,[140,524]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_2_1_0_2 : frontier 4 3 f2436_state_r2_0_2_0_2_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_0_2 : cutEval 4 f2436_state_r2_0_2_0_2_1_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r2_0_2_0_2_1_0_2]
  rfl
def f2436_state_r2_0_2_0_2_1_0_3 : CutState := ⟨11,[10242,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,530,1042]),(false,[162,290,546,1058]),(false,[]),(false,[140,524]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_2_1_0_3 : frontier 4 1 f2436_state_r2_0_2_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_0_3 : cutEval 4 f2436_state_r2_0_2_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2_1_0_3]
  rfl
end ShanDenseSearch
