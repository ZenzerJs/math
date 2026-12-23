import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep1Block00
import F2436Rep1Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r1_0_0_1 : CutState := ⟨15,[4616,8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,1034,2058]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,1036,2060,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r1_0_0_1 : frontier 4 1 f2436_state_r1_0_0_1 = [f2436_state_r1_0_0_1_0, f2436_state_r1_0_0_1_1, f2436_state_r1_0_0_1_2, f2436_state_r1_0_0_1_3, f2436_state_r1_0_0_1_4] := by decide +kernel
theorem f2436_done_r1_0_0_1 : cutEval 4 f2436_state_r1_0_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_0_1]
  simp [f2436_done_r1_0_0_1_0, f2436_done_r1_0_0_1_1, f2436_done_r1_0_0_1_2, f2436_done_r1_0_0_1_3, f2436_done_r1_0_0_1_4]
def f2436_state_r1_0_0_2 : CutState := ⟨15,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r1_0_0_2 : frontier 4 1 f2436_state_r1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r1_0_0_2 : cutEval 4 f2436_state_r1_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_0_2]
  rfl
def f2436_state_r1_0_0 : CutState := ⟨16,[8450,2305,7,56,73,896,3200,12416,5376],[(true,[4610,4616]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,530,1042,2066,4114]),(false,[162,546,1058,2082,4130]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068,8212]),(false,[164,292,1060,2084,8228]),(false,[196,324,2116,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r1_0_0 : frontier 4 1 f2436_state_r1_0_0 = [f2436_state_r1_0_0_0, f2436_state_r1_0_0_1, f2436_state_r1_0_0_2] := by decide +kernel
theorem f2436_done_r1_0_0 : cutEval 4 f2436_state_r1_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_0]
  simp [f2436_done_r1_0_0_0, f2436_done_r1_0_0_1, f2436_done_r1_0_0_2]
def f2436_state_r1_0_1_0 : CutState := ⟨15,[4612,8452,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8712,8720,8736]),(true,[9217,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,1042]),(false,[162,1058]),(false,[]),(false,[140,1036,2060]),(false,[148,1044,2068]),(false,[164,1060,2084]),(false,[196,2116]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r1_0_1_0 : frontier 4 4 f2436_state_r1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r1_0_1_0 : cutEval 4 f2436_state_r1_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r1_0_1_0]
  rfl
def f2436_state_r1_0_1_1_0 : CutState := ⟨14,[8705,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9218,9224,9232,9248]),(true,[10242,10248,10256,10272]),(false,[145,1041,4113]),(false,[161,1057,4129]),(false,[138,266,1034,2058,8202]),(false,[146,274,1042,2066,8210]),(false,[162,290,1058,2082,8226]),(false,[8258]),(false,[140,1036,2060]),(false,[148,532,1044,2068,4116]),(false,[164,548,1060,2084,4132]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r1_0_1_1_0 : frontier 4 5 f2436_state_r1_0_1_1_0 = [] := by decide +kernel
theorem f2436_done_r1_0_1_1_0 : cutEval 4 f2436_state_r1_0_1_1_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_1_1_0]
  rfl
def f2436_state_r1_0_1_1_1 : CutState := ⟨14,[8706,4616,8452,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,2058]),(false,[146,274,1042,2066]),(false,[162,290,1058,2082]),(false,[194,322,2114]),(false,[140,1036,2060]),(false,[532,1044]),(false,[548,1060]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r1_0_1_1_1 : frontier 4 5 f2436_state_r1_0_1_1_1 = [] := by decide +kernel
theorem f2436_done_r1_0_1_1_1 : cutEval 4 f2436_state_r1_0_1_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r1_0_1_1_1]
  rfl
def f2436_state_r1_0_1_1_2_0_0 : CutState := ⟨12,[10242,9217,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042]),(false,[1058]),(false,[194,322]),(false,[140,1036,2060]),(false,[2068]),(false,[]),(false,[]),(false,[1104,2128,4176]),(false,[608,1120])],0,11⟩
theorem f2436_children_r1_0_1_1_2_0_0 : frontier 4 1 f2436_state_r1_0_1_1_2_0_0 = [] := by decide +kernel
theorem f2436_done_r1_0_1_1_2_0_0 : cutEval 4 f2436_state_r1_0_1_1_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r1_0_1_1_2_0_0]
  rfl
def f2436_state_r1_0_1_1_2_0_1 : CutState := ⟨12,[10248,9217,8720,4616,8452,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,1034]),(false,[146,274,1042,2066]),(false,[1058,8226]),(false,[194,322,8258]),(false,[140,1036]),(false,[148,1044,2068,4116]),(false,[548,1060]),(false,[196]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r1_0_1_1_2_0_1 : frontier 4 3 f2436_state_r1_0_1_1_2_0_1 = [] := by decide +kernel
theorem f2436_done_r1_0_1_1_2_0_1 : cutEval 4 f2436_state_r1_0_1_1_2_0_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r1_0_1_1_2_0_1]
  rfl
end ShanDenseSearch
