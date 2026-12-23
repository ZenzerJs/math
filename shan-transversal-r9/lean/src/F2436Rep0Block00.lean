import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_0_0_0 : CutState := ⟨14,[9220,8705,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r0_0_0_0_0 : frontier 4 1 f2436_state_r0_0_0_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_0 : cutEval 4 f2436_state_r0_0_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_0_0]
  rfl
def f2436_state_r0_0_0_0_1_0 : CutState := ⟨13,[6146,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_0_1_0 : frontier 4 1 f2436_state_r0_0_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_0 : cutEval 4 f2436_state_r0_0_0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_0_1_0]
  rfl
def f2436_state_r0_0_0_0_1_1_0 : CutState := ⟨12,[10256,6148,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[146,530,4114]),(false,[2082]),(false,[]),(false,[140,268,524]),(false,[148,276,1044]),(false,[292,8228]),(false,[8260]),(false,[208,336,592,1104]),(false,[352,8288])],0,11⟩
theorem f2436_children_r0_0_0_0_1_1_0 : frontier 4 4 f2436_state_r0_0_0_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_1_0 : cutEval 4 f2436_state_r0_0_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_0_0_1_1_0]
  rfl
def f2436_state_r0_0_0_0_1_1_1 : CutState := ⟨12,[10272,6148,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[2066]),(false,[162,546,4130]),(false,[]),(false,[140,268,524]),(false,[276,8212]),(false,[164,292,1060]),(false,[8260]),(false,[336,8272]),(false,[224,352,608,1120])],0,11⟩
theorem f2436_children_r0_0_0_0_1_1_1 : frontier 4 4 f2436_state_r0_0_0_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_1_1 : cutEval 4 f2436_state_r0_0_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_0_0_1_1_1]
  rfl
def f2436_state_r0_0_0_0_1_1_2 : CutState := ⟨12,[6148,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[146,530,2066,4114]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,524]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_0_1_1_2 : frontier 4 1 f2436_state_r0_0_0_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_1_2 : cutEval 4 f2436_state_r0_0_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_0_1_1_2]
  rfl
def f2436_state_r0_0_0_0_1_1 : CutState := ⟨13,[6148,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[146,530,2066,4114]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,524]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_0_0_1_1 : frontier 4 1 f2436_state_r0_0_0_0_1_1 = [f2436_state_r0_0_0_0_1_1_0, f2436_state_r0_0_0_0_1_1_1, f2436_state_r0_0_0_0_1_1_2] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_1 : cutEval 4 f2436_state_r0_0_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_0_1_1]
  simp [f2436_done_r0_0_0_0_1_1_0, f2436_done_r0_0_0_0_1_1_1, f2436_done_r0_0_0_0_1_1_2]
def f2436_state_r0_0_0_0_1_2 : CutState := ⟨13,[6152,9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,524]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336]),(false,[224,352])],1,11⟩
theorem f2436_children_r0_0_0_0_1_2 : frontier 4 2 f2436_state_r0_0_0_0_1_2 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_2 : cutEval 4 f2436_state_r0_0_0_0_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r0_0_0_0_1_2]
  rfl
def f2436_state_r0_0_0_0_1_3 : CutState := ⟨13,[9224,8705,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,522,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],2,11⟩
theorem f2436_children_r0_0_0_0_1_3 : frontier 4 1 f2436_state_r0_0_0_0_1_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_0_1_3 : cutEval 4 f2436_state_r0_0_0_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_0_1_3]
  rfl
end ShanDenseSearch
