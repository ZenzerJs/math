import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_0_1_1_0_0 : CutState := ⟨11,[145,10244,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036]),(false,[276,532,1044]),(false,[164,1060]),(false,[]),(false,[336,2128]),(false,[224,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_1_1_0_0 : frontier 4 4 f2436_state_r2_0_2_0_1_1_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_0_0 : cutEval 4 f2436_state_r2_0_2_0_1_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_1_1_0_0]
  rfl
def f2436_state_r2_0_2_0_1_1_0_1 : CutState := ⟨11,[1041,10244,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,522]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036]),(false,[148,276,532]),(false,[164,292,548,1060]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_1_1_0_1 : frontier 4 4 f2436_state_r2_0_2_0_1_1_0_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_0_1 : cutEval 4 f2436_state_r2_0_2_0_1_1_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_1_1_0_1]
  rfl
def f2436_state_r2_0_2_0_1_1_0_2 : CutState := ⟨11,[8209,10244,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,522]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036]),(false,[148,276,532,1044]),(false,[164,292,548]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,10⟩
theorem f2436_children_r2_0_2_0_1_1_0_2 : frontier 4 4 f2436_state_r2_0_2_0_1_1_0_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_0_2 : cutEval 4 f2436_state_r2_0_2_0_1_1_0_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_1_1_0_2]
  rfl
def f2436_state_r2_0_2_0_1_1_0_3 : CutState := ⟨11,[10244,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,522]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036]),(false,[148,276,532,1044]),(false,[164,292,548,1060]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_1_1_0_3 : frontier 4 1 f2436_state_r2_0_2_0_1_1_0_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_0_3 : cutEval 4 f2436_state_r2_0_2_0_1_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1_1_0_3]
  rfl
def f2436_state_r2_0_2_0_1_1_0 : CutState := ⟨12,[10244,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522]),(false,[274,2066]),(false,[290,2082]),(false,[2114]),(false,[140,524,1036]),(false,[148,276,532,1044]),(false,[164,292,548,1060]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_1_1_0 : frontier 4 1 f2436_state_r2_0_2_0_1_1_0 = [f2436_state_r2_0_2_0_1_1_0_0, f2436_state_r2_0_2_0_1_1_0_1, f2436_state_r2_0_2_0_1_1_0_2, f2436_state_r2_0_2_0_1_1_0_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_0 : cutEval 4 f2436_state_r2_0_2_0_1_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1_1_0]
  simp [f2436_done_r2_0_2_0_1_1_0_0, f2436_done_r2_0_2_0_1_1_0_1, f2436_done_r2_0_2_0_1_1_0_2, f2436_done_r2_0_2_0_1_1_0_3]
def f2436_state_r2_0_2_0_1_1_1 : CutState := ⟨12,[10256,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522]),(false,[146,274,530,4114]),(false,[290,2082]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[148,276,532,1044]),(false,[292,8228]),(false,[]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_1_1_1 : frontier 4 5 f2436_state_r2_0_2_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_1 : cutEval 4 f2436_state_r2_0_2_0_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_2_0_1_1_1]
  rfl
def f2436_state_r2_0_2_0_1_1_2 : CutState := ⟨12,[10272,6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522]),(false,[274,2066]),(false,[162,290,546,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[276,8212]),(false,[164,292,548,1060]),(false,[]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_0_2_0_1_1_2 : frontier 4 6 f2436_state_r2_0_2_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_2 : cutEval 4 f2436_state_r2_0_2_0_1_1_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r2_0_2_0_1_1_2]
  rfl
def f2436_state_r2_0_2_0_1_1_3 : CutState := ⟨12,[6152,9218,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522]),(false,[146,274,530,2066,4114]),(false,[162,290,546,2082,4130]),(false,[194,2114,4162]),(false,[140,524,1036]),(false,[148,276,532,1044,8212]),(false,[164,292,548,1060,8228]),(false,[]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_0_1_1_3 : frontier 4 1 f2436_state_r2_0_2_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_1_1_3 : cutEval 4 f2436_state_r2_0_2_0_1_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_1_1_3]
  rfl
end ShanDenseSearch
