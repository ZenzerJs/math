import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block00
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_0_1_0_3 : CutState := ⟨13,[6176,8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,4113]),(false,[161,1057]),(false,[138,1034,2058]),(false,[146,530,2066,4114]),(false,[162,546,1058]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[276,2068]),(false,[164,292,1060,8228]),(false,[8260]),(false,[208,592,2128,4176]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_0_0_1_0_3 : frontier 4 2 f2436_state_r3_0_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_3 : cutEval 4 f2436_state_r3_0_0_1_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_0_1_0_3]
  rfl
def f2436_state_r3_0_0_1_0_4 : CutState := ⟨13,[8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_0_1_0_4 : frontier 4 1 f2436_state_r3_0_0_1_0_4 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_0_4 : cutEval 4 f2436_state_r3_0_0_1_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_0_4]
  rfl
def f2436_state_r3_0_0_1_0 : CutState := ⟨14,[8705,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_0_1_0 : frontier 4 1 f2436_state_r3_0_0_1_0 = [f2436_state_r3_0_0_1_0_0, f2436_state_r3_0_0_1_0_1, f2436_state_r3_0_0_1_0_2, f2436_state_r3_0_0_1_0_3, f2436_state_r3_0_0_1_0_4] := by decide +kernel
theorem f2436_done_r3_0_0_1_0 : cutEval 4 f2436_state_r3_0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_0]
  simp [f2436_done_r3_0_0_1_0_0, f2436_done_r3_0_0_1_0_1, f2436_done_r3_0_0_1_0_2, f2436_done_r3_0_0_1_0_3, f2436_done_r3_0_0_1_0_4]
def f2436_state_r3_0_0_1_1_0 : CutState := ⟨13,[6146,8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034]),(false,[530,1042]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,2068]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_1_0 : frontier 4 5 f2436_state_r3_0_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_1_0 : cutEval 4 f2436_state_r3_0_0_1_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_0_1_1_0]
  rfl
def f2436_state_r3_0_0_1_1_1 : CutState := ⟨13,[6148,8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,1036]),(false,[148,276,1044]),(false,[164,292,1060]),(false,[196,324]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_1_1 : frontier 4 5 f2436_state_r3_0_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_1_1 : cutEval 4 f2436_state_r3_0_0_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_0_0_1_1_1]
  rfl
def f2436_state_r3_0_0_1_1_2 : CutState := ⟨13,[6160,8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,529,1041,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042]),(false,[546]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,1044]),(false,[292,2084]),(false,[196,324,2116]),(false,[208,592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_0_0_1_1_2 : frontier 4 2 f2436_state_r3_0_0_1_1_2 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_1_2 : cutEval 4 f2436_state_r3_0_0_1_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_0_1_1_2]
  rfl
def f2436_state_r3_0_0_1_1_3 : CutState := ⟨13,[6176,8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,8225]),(false,[138,1034,2058]),(false,[530]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060]),(false,[276,2068]),(false,[164,292,1060]),(false,[196,324,2116]),(false,[208,592,2128,4176]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_0_0_1_1_3 : frontier 4 2 f2436_state_r3_0_0_1_1_3 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_1_3 : cutEval 4 f2436_state_r3_0_0_1_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_0_1_1_3]
  rfl
def f2436_state_r3_0_0_1_1_4 : CutState := ⟨13,[8708,4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[530,1042]),(false,[546,1058]),(false,[]),(false,[140,268,1036,2060]),(false,[148,276,1044,2068]),(false,[164,292,1060,2084]),(false,[196,324,2116]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_0_0_1_1_4 : frontier 4 1 f2436_state_r3_0_0_1_1_4 = [] := by decide +kernel
theorem f2436_done_r3_0_0_1_1_4 : cutEval 4 f2436_state_r3_0_0_1_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_0_1_1_4]
  rfl
end ShanDenseSearch
