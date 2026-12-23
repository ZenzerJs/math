import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_0_0 : CutState := ⟨15,[4610,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,1042,2066]),(false,[162,1058,2082]),(false,[194,2114]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,1044]),(false,[164,1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r3_0_0_0 : frontier 4 6 f2436_state_r3_0_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_0_0 : cutEval 4 f2436_state_r3_0_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r3_0_0_0]
  rfl
def f2436_state_r3_0_0_1_0_0 : CutState := ⟨13,[6146,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,530,1042]),(false,[162,546,1058]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_0_0 : frontier 4 1 f2436_state_r3_0_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_0 : cutEval 4 f2436_state_r3_0_0_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_0_0]
  rfl
def f2436_state_r3_0_0_1_0_1_0 : CutState := ⟨12,[10248,6148,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034]),(false,[146,530,2066,4114]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,1036]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[2128]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_0_1_0_1_0 : frontier 4 3 f2436_state_r3_0_0_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_1_0 : cutEval 4 f2436_state_r3_0_0_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_0_0_1_0_1_0]
  rfl
def f2436_state_r3_0_0_1_0_1_1 : CutState := ⟨12,[10256,6148,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,4114]),(false,[2082]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044]),(false,[292,8228]),(false,[8260]),(false,[208,592,1104,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r3_0_0_1_0_1_1 : frontier 4 4 f2436_state_r3_0_0_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_1_1 : cutEval 4 f2436_state_r3_0_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_0_1_0_1_1]
  rfl
def f2436_state_r3_0_0_1_0_1_2 : CutState := ⟨12,[10272,6148,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[2066]),(false,[162,546,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[276,8212]),(false,[164,292,1060]),(false,[8260]),(false,[2128]),(false,[224,608,1120,4192])],0,11⟩
theorem f2436_children_r3_0_0_1_0_1_2 : frontier 4 4 f2436_state_r3_0_0_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_1_2 : cutEval 4 f2436_state_r3_0_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_0_1_0_1_2]
  rfl
def f2436_state_r3_0_0_1_0_1_3 : CutState := ⟨12,[6148,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,2066,4114]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_0_1_3 : frontier 4 1 f2436_state_r3_0_0_1_0_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_1_3 : cutEval 4 f2436_state_r3_0_0_1_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_0_1_3]
  rfl
def f2436_state_r3_0_0_1_0_1 : CutState := ⟨13,[6148,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,2066,4114]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,1036,8204]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_0_1 : frontier 4 1 f2436_state_r3_0_0_1_0_1 = [f2436_state_r3_0_0_1_0_1_0, f2436_state_r3_0_0_1_0_1_1, f2436_state_r3_0_0_1_0_1_2, f2436_state_r3_0_0_1_0_1_3] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_1 : cutEval 4 f2436_state_r3_0_0_1_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_0_1]
  simp [f2436_done_r3_0_0_1_0_1_0, f2436_done_r3_0_0_1_0_1_1, f2436_done_r3_0_0_1_0_1_2, f2436_done_r3_0_0_1_0_1_3]
def f2436_state_r3_0_0_1_0_2 : CutState := ⟨13,[6160,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,1042]),(false,[162,546,2082,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,8212]),(false,[292,2084]),(false,[8260]),(false,[208,592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_0_2 : frontier 4 2 f2436_state_r3_0_0_1_0_2 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_2 : cutEval 4 f2436_state_r3_0_0_1_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_0_1_0_2]
  rfl
end ShanDenseSearch
