import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block21
import F2436Rep8Block42
import F2436Rep8Block62
import F2436Rep8Block79
import F2436Rep8Block94
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0 : CutState := ⟨17,[2305,7,56,73,896,3200,12416,5376],[(true,[2562,2564,2568,2576,2592]),(true,[4609,4610,4612,4616,4624,4640]),(true,[8705,8706,8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10242,10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,530,1042,2066,4114,8210]),(false,[162,290,546,1058,2082,4130,8226]),(false,[194,322,2114,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,532,1044,2068,4116,8212]),(false,[164,292,548,1060,2084,4132,8228]),(false,[196,324,2116,4164,8260]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],5,11⟩
theorem f2436_children_r8_0 : frontier 4 1 f2436_state_r8_0 = [f2436_state_r8_0_0, f2436_state_r8_0_1, f2436_state_r8_0_2, f2436_state_r8_0_3, f2436_state_r8_0_4, f2436_state_r8_0_5] := by decide +kernel
theorem f2436_done_r8_0 : cutEval 4 f2436_state_r8_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0]
  simp [f2436_done_r8_0_0, f2436_done_r8_0_1, f2436_done_r8_0_2, f2436_done_r8_0_3, f2436_done_r8_0_4, f2436_done_r8_0_5]
def f2436_state_r8_1_0_0_0 : CutState := ⟨14,[8708,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232,9248]),(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[1042,8210]),(false,[1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],2,11⟩
theorem f2436_children_r8_1_0_0_0 : frontier 4 5 f2436_state_r8_1_0_0_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_0 : cutEval 4 f2436_state_r8_1_0_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_0_0]
  rfl
def f2436_state_r8_1_0_0_1_0 : CutState := ⟨13,[9217,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_0_1_0 : frontier 4 1 f2436_state_r8_1_0_0_1_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_0 : cutEval 4 f2436_state_r8_1_0_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_0]
  rfl
def f2436_state_r8_1_0_0_1_1 : CutState := ⟨13,[9218,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[146]),(false,[162]),(false,[]),(false,[140,268,1036,2060,4108]),(false,[148]),(false,[164]),(false,[]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_0_1_1 : frontier 4 1 f2436_state_r8_1_0_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_1 : cutEval 4 f2436_state_r8_1_0_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_1]
  rfl
def f2436_state_r8_1_0_0_1_2_0 : CutState := ⟨12,[10256,9220,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042]),(false,[8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,4116]),(false,[2084]),(false,[2116,4164]),(false,[592,1104]),(false,[8288])],0,11⟩
theorem f2436_children_r8_1_0_0_1_2_0 : frontier 4 4 f2436_state_r8_1_0_0_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_2_0 : cutEval 4 f2436_state_r8_1_0_0_1_2_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_0_1_2_0]
  rfl
def f2436_state_r8_1_0_0_1_2_1 : CutState := ⟨12,[10272,9220,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138,1034]),(false,[8210]),(false,[162,1058]),(false,[]),(false,[140,268,2060,4108]),(false,[2068]),(false,[164,4132]),(false,[2116,4164]),(false,[8272]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_1_0_0_1_2_1 : frontier 4 4 f2436_state_r8_1_0_0_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_2_1 : cutEval 4 f2436_state_r8_1_0_0_1_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_0_1_2_1]
  rfl
def f2436_state_r8_1_0_0_1_2_2 : CutState := ⟨12,[9220,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_0_1_2_2 : frontier 4 1 f2436_state_r8_1_0_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_2_2 : cutEval 4 f2436_state_r8_1_0_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_2_2]
  rfl
def f2436_state_r8_1_0_0_1_2 : CutState := ⟨13,[9220,8712,4610,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034]),(false,[146,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,268,2060,4108]),(false,[148,2068,4116]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[608,1120,8288])],1,11⟩
theorem f2436_children_r8_1_0_0_1_2 : frontier 4 1 f2436_state_r8_1_0_0_1_2 = [f2436_state_r8_1_0_0_1_2_0, f2436_state_r8_1_0_0_1_2_1, f2436_state_r8_1_0_0_1_2_2] := by decide +kernel
theorem f2436_done_r8_1_0_0_1_2 : cutEval 4 f2436_state_r8_1_0_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_0_1_2]
  simp [f2436_done_r8_1_0_0_1_2_0, f2436_done_r8_1_0_0_1_2_1, f2436_done_r8_1_0_0_1_2_2]
end ShanDenseSearch
