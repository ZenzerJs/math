import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block02
import F2436Rep8Block03
import F2436Rep8Block10
import F2436Rep8Block15
import F2436Rep8Block17
import F2436Rep8Block18
import F2436Rep8Block20
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_4_4 : CutState := ⟨14,[4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r8_0_0_4_4 : frontier 4 1 f2436_state_r8_0_0_4_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_4_4 : cutEval 4 f2436_state_r8_0_0_4_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4_4]
  rfl
def f2436_state_r8_0_0_4 : CutState := ⟨15,[4640,2562,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,1042,4114]),(false,[162,290,1058,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[2084]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,352,1120,2144,8288])],3,11⟩
theorem f2436_children_r8_0_0_4 : frontier 4 1 f2436_state_r8_0_0_4 = [f2436_state_r8_0_0_4_0, f2436_state_r8_0_0_4_1, f2436_state_r8_0_0_4_2, f2436_state_r8_0_0_4_3, f2436_state_r8_0_0_4_4] := by decide +kernel
theorem f2436_done_r8_0_0_4 : cutEval 4 f2436_state_r8_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_4]
  simp [f2436_done_r8_0_0_4_0, f2436_done_r8_0_0_4_1, f2436_done_r8_0_0_4_2, f2436_done_r8_0_0_4_3, f2436_done_r8_0_0_4_4]
def f2436_state_r8_0_0_5 : CutState := ⟨15,[2562,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r8_0_0_5 : frontier 4 1 f2436_state_r8_0_0_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_5 : cutEval 4 f2436_state_r8_0_0_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_5]
  rfl
def f2436_state_r8_0_0 : CutState := ⟨16,[2562,2305,7,56,73,896,3200,12416,5376],[(true,[4609,4612,4616,4624,4640]),(true,[8705,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],4,11⟩
theorem f2436_children_r8_0_0 : frontier 4 1 f2436_state_r8_0_0 = [f2436_state_r8_0_0_0, f2436_state_r8_0_0_1, f2436_state_r8_0_0_2, f2436_state_r8_0_0_3, f2436_state_r8_0_0_4, f2436_state_r8_0_0_5] := by decide +kernel
theorem f2436_done_r8_0_0 : cutEval 4 f2436_state_r8_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0]
  simp [f2436_done_r8_0_0_0, f2436_done_r8_0_0_1, f2436_done_r8_0_0_2, f2436_done_r8_0_0_3, f2436_done_r8_0_0_4, f2436_done_r8_0_0_5]
def f2436_state_r8_0_1_0_0 : CutState := ⟨14,[8706,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[2066,4114]),(false,[2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108,8204]),(false,[1044,8212]),(false,[1060,8228]),(false,[]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r8_0_1_0_0 : frontier 4 5 f2436_state_r8_0_1_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_0 : cutEval 4 f2436_state_r8_0_1_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_0_0]
  rfl
def f2436_state_r8_0_1_0_1_0 : CutState := ⟨13,[9217,8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145]),(false,[161]),(false,[138,266,1034,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,1044,4116,8212]),(false,[164,292,1060,4132,8228]),(false,[196]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_1_0 : frontier 4 3 f2436_state_r8_0_1_0_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_0 : cutEval 4 f2436_state_r8_0_1_0_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r8_0_1_0_1_0]
  rfl
def f2436_state_r8_0_1_0_1_1 : CutState := ⟨13,[9218,8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,2058,4106]),(false,[530,2066,4114]),(false,[546,2082,4130]),(false,[2114,4162]),(false,[140,268,1036,4108]),(false,[148,276,1044,8212]),(false,[164,292,1060,8228]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_1_1 : frontier 4 5 f2436_state_r8_0_1_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_1 : cutEval 4 f2436_state_r8_0_1_0_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_1_0_1_1]
  rfl
def f2436_state_r8_0_1_0_1_2 : CutState := ⟨13,[9220,8712,4609,2564,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,2058,4106]),(false,[530]),(false,[546]),(false,[]),(false,[140,268,4108]),(false,[148,276,4116]),(false,[164,292,4132]),(false,[196,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_0_1_0_1_2 : frontier 4 2 f2436_state_r8_0_1_0_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_1_0_1_2 : cutEval 4 f2436_state_r8_0_1_0_1_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r8_0_1_0_1_2]
  rfl
end ShanDenseSearch
