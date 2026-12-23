import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep9Block17
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_0_2_0_0_2_1 : CutState := ⟨12,[10272,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,1034,4106]),(false,[274,8210]),(false,[162,290,1058]),(false,[]),(false,[140,524,2060,4108]),(false,[2068]),(false,[548,4132]),(false,[2116,4164]),(false,[336,2128,8272]),(false,[224,352,1120])],0,11⟩
theorem f2436_children_r9_0_2_0_0_2_1 : frontier 4 5 f2436_state_r9_0_2_0_0_2_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_2_1 : cutEval 4 f2436_state_r9_0_2_0_0_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_0_0_2_1]
  rfl
def f2436_state_r9_0_2_0_0_2_2 : CutState := ⟨12,[9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r9_0_2_0_0_2_2 : frontier 4 1 f2436_state_r9_0_2_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_2_2 : cutEval 4 f2436_state_r9_0_2_0_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0_2_2]
  rfl
def f2436_state_r9_0_2_0_0_2 : CutState := ⟨13,[9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r9_0_2_0_0_2 : frontier 4 1 f2436_state_r9_0_2_0_0_2 = [f2436_state_r9_0_2_0_0_2_0, f2436_state_r9_0_2_0_0_2_1, f2436_state_r9_0_2_0_0_2_2] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_2 : cutEval 4 f2436_state_r9_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0_2]
  simp [f2436_done_r9_0_2_0_0_2_0, f2436_done_r9_0_2_0_0_2_1, f2436_done_r9_0_2_0_0_2_2]
def f2436_state_r9_0_2_0_0_3 : CutState := ⟨13,[9232,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r9_0_2_0_0_3 : frontier 4 6 f2436_state_r9_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_3 : cutEval 4 f2436_state_r9_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_0_2_0_0_3]
  rfl
def f2436_state_r9_0_2_0_0_4_0 : CutState := ⟨12,[10244,9248,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,1034,4106]),(false,[274,8210]),(false,[290]),(false,[]),(false,[140,524,1036,4108]),(false,[532]),(false,[548,4132]),(false,[4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r9_0_2_0_0_4_0 : frontier 4 3 f2436_state_r9_0_2_0_0_4_0 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_4_0 : cutEval 4 f2436_state_r9_0_2_0_0_4_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r9_0_2_0_0_4_0]
  rfl
def f2436_state_r9_0_2_0_0_4_1 : CutState := ⟨12,[10256,9248,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161]),(false,[138,1034,4106]),(false,[146,274,1042]),(false,[290]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[2084]),(false,[2116,4164]),(false,[208,336,1104]),(false,[352,2144])],0,11⟩
theorem f2436_children_r9_0_2_0_0_4_1 : frontier 4 5 f2436_state_r9_0_2_0_0_4_1 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_4_1 : cutEval 4 f2436_state_r9_0_2_0_0_4_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_0_2_0_0_4_1]
  rfl
def f2436_state_r9_0_2_0_0_4_2 : CutState := ⟨12,[9248,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r9_0_2_0_0_4_2 : frontier 4 1 f2436_state_r9_0_2_0_0_4_2 = [] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_4_2 : cutEval 4 f2436_state_r9_0_2_0_0_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0_4_2]
  rfl
def f2436_state_r9_0_2_0_0_4 : CutState := ⟨13,[9248,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,1041,8209]),(false,[161]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,4130]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r9_0_2_0_0_4 : frontier 4 1 f2436_state_r9_0_2_0_0_4 = [f2436_state_r9_0_2_0_0_4_0, f2436_state_r9_0_2_0_0_4_1, f2436_state_r9_0_2_0_0_4_2] := by decide +kernel
theorem f2436_done_r9_0_2_0_0_4 : cutEval 4 f2436_state_r9_0_2_0_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_0_2_0_0_4]
  simp [f2436_done_r9_0_2_0_0_4_0, f2436_done_r9_0_2_0_0_4_1, f2436_done_r9_0_2_0_0_4_2]
end ShanDenseSearch
