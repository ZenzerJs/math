import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block06
import F2436Rep6Block12
import F2436Rep6Block22
import F2436Rep6Block28
import F2436Rep6Block29
import F2436Rep6Block30
import F2436Rep6Block31
import F2436Rep6Block32
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_0_4_5 : CutState := ⟨15,[2592,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,11⟩
theorem f2436_children_r6_0_4_5 : frontier 4 1 f2436_state_r6_0_4_5 = [] := by decide +kernel
theorem f2436_done_r6_0_4_5 : cutEval 4 f2436_state_r6_0_4_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4_5]
  rfl
def f2436_state_r6_0_4 : CutState := ⟨16,[2592,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160]),(true,[10242,10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[530,2066,4114]),(false,[162,290,1058,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[164,292,1060,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[592,2128,4176]),(false,[224,352,1120,4192,8288])],4,11⟩
theorem f2436_children_r6_0_4 : frontier 4 1 f2436_state_r6_0_4 = [f2436_state_r6_0_4_0, f2436_state_r6_0_4_1, f2436_state_r6_0_4_2, f2436_state_r6_0_4_3, f2436_state_r6_0_4_4, f2436_state_r6_0_4_5] := by decide +kernel
theorem f2436_done_r6_0_4 : cutEval 4 f2436_state_r6_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_4]
  simp [f2436_done_r6_0_4_0, f2436_done_r6_0_4_1, f2436_done_r6_0_4_2, f2436_done_r6_0_4_3, f2436_done_r6_0_4_4, f2436_done_r6_0_4_5]
def f2436_state_r6_0_5 : CutState := ⟨16,[2305,7,56,73,896,3200,12416,5376],[(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r6_0_5 : frontier 4 1 f2436_state_r6_0_5 = [] := by decide +kernel
theorem f2436_done_r6_0_5 : cutEval 4 f2436_state_r6_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0_5]
  rfl
def f2436_state_r6_0 : CutState := ⟨17,[2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[6146,6148,6152,6160,6176]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r6_0 : frontier 4 1 f2436_state_r6_0 = [f2436_state_r6_0_0, f2436_state_r6_0_1, f2436_state_r6_0_2, f2436_state_r6_0_3, f2436_state_r6_0_4, f2436_state_r6_0_5] := by decide +kernel
theorem f2436_done_r6_0 : cutEval 4 f2436_state_r6_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_0]
  simp [f2436_done_r6_0_0, f2436_done_r6_0_1, f2436_done_r6_0_2, f2436_done_r6_0_3, f2436_done_r6_0_4, f2436_done_r6_0_5]
def f2436_state_r6_1_0_0 : CutState := ⟨15,[8706,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6148,6152,6160,6176]),(true,[10244,10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[8212]),(false,[8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r6_1_0_0 : frontier 4 4 f2436_state_r6_1_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_0_0 : cutEval 4 f2436_state_r6_1_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_0_0]
  rfl
def f2436_state_r6_1_0_1_0_0_0 : CutState := ⟨12,[10256,6152,9217,8708,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,1036]),(false,[148,276,4116]),(false,[292,2084]),(false,[]),(false,[208,336,592,4176]),(false,[352,2144])],0,11⟩
theorem f2436_children_r6_1_0_1_0_0_0 : frontier 4 4 f2436_state_r6_1_0_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_0_1_0_0_0 : cutEval 4 f2436_state_r6_1_0_1_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_0_1_0_0_0]
  rfl
def f2436_state_r6_1_0_1_0_0_1 : CutState := ⟨12,[10272,6152,9217,8708,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[8210]),(false,[546,1058]),(false,[578]),(false,[140,268,1036]),(false,[276,2068]),(false,[164,292,4132]),(false,[]),(false,[336,2128]),(false,[224,352,608,4192])],0,11⟩
theorem f2436_children_r6_1_0_1_0_0_1 : frontier 4 4 f2436_state_r6_1_0_1_0_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_0_1_0_0_1 : cutEval 4 f2436_state_r6_1_0_1_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_0_1_0_0_1]
  rfl
def f2436_state_r6_1_0_1_0_0_2 : CutState := ⟨12,[6152,9217,8708,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,522,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[]),(false,[208,336,592,2128,4176]),(false,[224,352,608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_0_1_0_0_2 : frontier 4 1 f2436_state_r6_1_0_1_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_0_1_0_0_2 : cutEval 4 f2436_state_r6_1_0_1_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_0_1_0_0_2]
  rfl
end ShanDenseSearch
