import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block00
import F2436Rep8Block01
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_0_0_0_3_1 : CutState := ⟨13,[9218,8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,4106]),(false,[]),(false,[162,290,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_0_3_1 : frontier 4 1 f2436_state_r8_0_0_0_3_1 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_1 : cutEval 4 f2436_state_r8_0_0_0_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_3_1]
  rfl
def f2436_state_r8_0_0_0_3_2 : CutState := ⟨13,[9220,8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_0_0_0_3_2 : frontier 4 4 f2436_state_r8_0_0_0_3_2 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_2 : cutEval 4 f2436_state_r8_0_0_0_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_0_0_0_3_2]
  rfl
def f2436_state_r8_0_0_0_3_3 : CutState := ⟨13,[9224,8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,4106]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,268,524,2060,4108]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r8_0_0_0_3_3 : frontier 4 6 f2436_state_r8_0_0_0_3_3 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_3 : cutEval 4 f2436_state_r8_0_0_0_3_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r8_0_0_0_3_3]
  rfl
def f2436_state_r8_0_0_0_3_4 : CutState := ⟨13,[9232,8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[]),(false,[162,290,1058]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[]),(false,[2116,4164]),(false,[592]),(false,[224,352,1120])],1,11⟩
theorem f2436_children_r8_0_0_0_3_4 : frontier 4 1 f2436_state_r8_0_0_0_3_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_4 : cutEval 4 f2436_state_r8_0_0_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_3_4]
  rfl
def f2436_state_r8_0_0_0_3_5 : CutState := ⟨13,[8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_0_3_5 : frontier 4 1 f2436_state_r8_0_0_0_3_5 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_3_5 : cutEval 4 f2436_state_r8_0_0_0_3_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_3_5]
  rfl
def f2436_state_r8_0_0_0_3 : CutState := ⟨14,[8736,4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232]),(true,[10244,10248,10256]),(false,[145,1041,8209]),(false,[161,1057]),(false,[138,266,1034,4106,8202]),(false,[1042,8210]),(false,[162,290,1058,4130]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532]),(false,[2084,4132]),(false,[2116,4164]),(false,[592,1104,8272]),(false,[224,352,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_0_0_0_3 : frontier 4 1 f2436_state_r8_0_0_0_3 = [f2436_state_r8_0_0_0_3_0, f2436_state_r8_0_0_0_3_1, f2436_state_r8_0_0_0_3_2, f2436_state_r8_0_0_0_3_3, f2436_state_r8_0_0_0_3_4, f2436_state_r8_0_0_0_3_5] := by decide +kernel
theorem f2436_done_r8_0_0_0_3 : cutEval 4 f2436_state_r8_0_0_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_3]
  simp [f2436_done_r8_0_0_0_3_0, f2436_done_r8_0_0_0_3_1, f2436_done_r8_0_0_0_3_2, f2436_done_r8_0_0_0_3_3, f2436_done_r8_0_0_0_3_4, f2436_done_r8_0_0_0_3_5]
def f2436_state_r8_0_0_0_4 : CutState := ⟨14,[4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_0_0_0_4 : frontier 4 1 f2436_state_r8_0_0_0_4 = [] := by decide +kernel
theorem f2436_done_r8_0_0_0_4 : cutEval 4 f2436_state_r8_0_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0_4]
  rfl
def f2436_state_r8_0_0_0 : CutState := ⟨15,[4609,2562,2305,7,56,73,896,3200,12416,5376],[(true,[8708,8712,8720,8736]),(true,[9217,9218,9220,9224,9232,9248]),(true,[10244,10248,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,266,1034,4106,8202]),(false,[146,274,1042,4114,8210]),(false,[162,290,1058,4130,8226]),(false,[194,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,592,1104,2128,4176,8272]),(false,[224,352,608,1120,2144,4192,8288])],3,11⟩
theorem f2436_children_r8_0_0_0 : frontier 4 1 f2436_state_r8_0_0_0 = [f2436_state_r8_0_0_0_0, f2436_state_r8_0_0_0_1, f2436_state_r8_0_0_0_2, f2436_state_r8_0_0_0_3, f2436_state_r8_0_0_0_4] := by decide +kernel
theorem f2436_done_r8_0_0_0 : cutEval 4 f2436_state_r8_0_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_0_0_0]
  simp [f2436_done_r8_0_0_0_0, f2436_done_r8_0_0_0_1, f2436_done_r8_0_0_0_2, f2436_done_r8_0_0_0_3, f2436_done_r8_0_0_0_4]
end ShanDenseSearch
