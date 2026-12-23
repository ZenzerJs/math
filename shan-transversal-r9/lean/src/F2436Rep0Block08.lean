import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block01
import F2436Rep0Block02
import F2436Rep0Block04
import F2436Rep0Block06
import F2436Rep0Block07
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_0_4_3 : CutState := ⟨14,[9232,8736,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(true,[10244,10248]),(false,[145,529,4113]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530]),(false,[162,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[164,292,1060]),(false,[196,324,2116,8260]),(false,[592]),(false,[224,352,1120])],2,11⟩
theorem f2436_children_r0_0_0_4_3 : frontier 4 3 f2436_state_r0_0_0_4_3 = [] := by decide +kernel
theorem f2436_done_r0_0_0_4_3 : cutEval 4 f2436_state_r0_0_0_4_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r0_0_0_4_3]
  rfl
def f2436_state_r0_0_0_4_4 : CutState := ⟨14,[8736,8450,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_0_0_4_4 : frontier 4 1 f2436_state_r0_0_0_4_4 = [] := by decide +kernel
theorem f2436_done_r0_0_0_4_4 : cutEval 4 f2436_state_r0_0_0_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_4_4]
  rfl
def f2436_state_r0_0_0_4 : CutState := ⟨15,[8736,8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034,2058,4106]),(false,[530,1042]),(false,[162,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[1044,8212]),(false,[164,292,1060,2084]),(false,[196,324,2116,8260]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],3,11⟩
theorem f2436_children_r0_0_0_4 : frontier 4 1 f2436_state_r0_0_0_4 = [f2436_state_r0_0_0_4_0, f2436_state_r0_0_0_4_1, f2436_state_r0_0_0_4_2, f2436_state_r0_0_0_4_3, f2436_state_r0_0_0_4_4] := by decide +kernel
theorem f2436_done_r0_0_0_4 : cutEval 4 f2436_state_r0_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_4]
  simp [f2436_done_r0_0_0_4_0, f2436_done_r0_0_0_4_1, f2436_done_r0_0_0_4_2, f2436_done_r0_0_0_4_3, f2436_done_r0_0_0_4_4]
def f2436_state_r0_0_0_5 : CutState := ⟨15,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r0_0_0_5 : frontier 4 1 f2436_state_r0_0_0_5 = [] := by decide +kernel
theorem f2436_done_r0_0_0_5 : cutEval 4 f2436_state_r0_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0_5]
  rfl
def f2436_state_r0_0_0 : CutState := ⟨16,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r0_0_0 : frontier 4 1 f2436_state_r0_0_0 = [f2436_state_r0_0_0_0, f2436_state_r0_0_0_1, f2436_state_r0_0_0_2, f2436_state_r0_0_0_3, f2436_state_r0_0_0_4, f2436_state_r0_0_0_5] := by decide +kernel
theorem f2436_done_r0_0_0 : cutEval 4 f2436_state_r0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_0]
  simp [f2436_done_r0_0_0_0, f2436_done_r0_0_0_1, f2436_done_r0_0_0_2, f2436_done_r0_0_0_3, f2436_done_r0_0_0_4, f2436_done_r0_0_0_5]
def f2436_state_r0_0_1_0_0 : CutState := ⟨14,[9218,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[]),(false,[140,524,1036,2060,4108]),(false,[148,532,1044]),(false,[164,548,1060]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r0_0_1_0_0 : frontier 4 1 f2436_state_r0_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_0 : cutEval 4 f2436_state_r0_0_1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0_0]
  rfl
def f2436_state_r0_0_1_0_1_0 : CutState := ⟨13,[6146,9224,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[8258]),(false,[140,524,2060,4108]),(false,[148,532,2068,4116]),(false,[164,548,2084,4132]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_1_0_1_0 : frontier 4 5 f2436_state_r0_0_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_1_0 : cutEval 4 f2436_state_r0_0_1_0_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_1_0_1_0]
  rfl
def f2436_state_r0_0_1_0_1_1 : CutState := ⟨13,[6148,9224,8705,8452,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[162,290,2082]),(false,[]),(false,[140,524]),(false,[148,532,1044]),(false,[164,548,1060]),(false,[]),(false,[208,336,592,1104,8272]),(false,[224,352,608,1120,8288])],1,11⟩
theorem f2436_children_r0_0_1_0_1_1 : frontier 4 1 f2436_state_r0_0_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r0_0_1_0_1_1 : cutEval 4 f2436_state_r0_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_1_0_1_1]
  rfl
end ShanDenseSearch
