import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block04
import F2436Rep8Block06
import F2436Rep8Block08
import F2436Rep8Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_2_3_5 : CutState := ⟨13,[8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_2_3_5 : frontier 4 1 f2436_state_r8_0_0_2_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_3_5 : cutEval 4 f2436_state_r8_0_0_2_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3_5]
  rfl
def f2436_state_r8_0_0_2_3 : CutState := ⟨14,[8736,4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,266,1034,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_2_3 : frontier 4 1 f2436_state_r8_0_0_2_3 = [f2436_state_r8_0_0_2_3_0, f2436_state_r8_0_0_2_3_1, f2436_state_r8_0_0_2_3_2, f2436_state_r8_0_0_2_3_3, f2436_state_r8_0_0_2_3_4, f2436_state_r8_0_0_2_3_5] := by decide +kernel
theorem f2436_done_r8_0_0_2_3 : cutEval 4 f2436_state_r8_0_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_3]
  simp [f2436_done_r8_0_0_2_3_0, f2436_done_r8_0_0_2_3_1, f2436_done_r8_0_0_2_3_2, f2436_done_r8_0_0_2_3_3, f2436_done_r8_0_0_2_3_4, f2436_done_r8_0_0_2_3_5]
def f2436_state_r8_0_0_2_4 : CutState := ⟨14,[4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_0_0_2_4 : frontier 4 1 f2436_state_r8_0_0_2_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_2_4 : cutEval 4 f2436_state_r8_0_0_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2_4]
  rfl
def f2436_state_r8_0_0_2 : CutState := ⟨15,[4616,2562,2305,7,56,73,896,3200,12416,5376],[(true,[8705,8708,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,529,1041,4113,8209]),(false,[161,545,1057,4129,8225]),(false,[138,266,1034,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,322,4162,8258]),(false,[140,268,1036,2060,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r8_0_0_2 : frontier 4 1 f2436_state_r8_0_0_2 = [f2436_state_r8_0_0_2_0, f2436_state_r8_0_0_2_1, f2436_state_r8_0_0_2_2, f2436_state_r8_0_0_2_3, f2436_state_r8_0_0_2_4] := by decide +kernel
theorem f2436_done_r8_0_0_2 : cutEval 4 f2436_state_r8_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_2]
  simp [f2436_done_r8_0_0_2_0, f2436_done_r8_0_0_2_1, f2436_done_r8_0_0_2_2, f2436_done_r8_0_0_2_3, f2436_done_r8_0_0_2_4]
def f2436_state_r8_0_0_3_0_0 : CutState := ⟨13,[9218,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256,10272]),(false,[145,1041]),(false,[161,1057,4129]),(false,[138,266,4106]),(false,[146,274]),(false,[162,4130]),(false,[]),(false,[268,524,1036,2060,4108,8204]),(false,[]),(false,[548]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_3_0_0 : frontier 4 1 f2436_state_r8_0_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_0 : cutEval 4 f2436_state_r8_0_0_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_0]
  rfl
def f2436_state_r8_0_0_3_0_1_0 : CutState := ⟨12,[10248,9220,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[266,1034,4106]),(false,[146,274,1042,8210]),(false,[1058]),(false,[8258]),(false,[140,268,524,4108]),(false,[2068]),(false,[548,2084,4132]),(false,[]),(false,[336,2128,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_0_3_0_1_0 : frontier 4 4 f2436_state_r8_0_0_3_0_1_0 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_1_0 : cutEval 4 f2436_state_r8_0_0_3_0_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_3_0_1_0]
  rfl
def f2436_state_r8_0_0_3_0_1_1 : CutState := ⟨12,[10256,9220,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[266,1034,4106,8202]),(false,[146,274,1042]),(false,[]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[]),(false,[2084]),(false,[]),(false,[208,336,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r8_0_0_3_0_1_1 : frontier 4 1 f2436_state_r8_0_0_3_0_1_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_1_1 : cutEval 4 f2436_state_r8_0_0_3_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_3_0_1_1]
  rfl
def f2436_state_r8_0_0_3_0_1_2 : CutState := ⟨12,[10272,9220,8705,4624,2562,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,4129]),(false,[266,1034,4106,8202]),(false,[274,8210]),(false,[1058]),(false,[8258]),(false,[140,268,524,2060,4108]),(false,[2068]),(false,[548,4132]),(false,[]),(false,[336,2128,8272]),(false,[608,1120,4192])],0,11⟩
theorem f2436_children_r8_0_0_3_0_1_2 : frontier 4 5 f2436_state_r8_0_0_3_0_1_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_3_0_1_2 : cutEval 4 f2436_state_r8_0_0_3_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_0_0_3_0_1_2]
  rfl
end ShanDenseSearch
