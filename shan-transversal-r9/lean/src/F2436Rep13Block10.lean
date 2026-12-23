import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep13Block09
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_0_2_0_0_2_1_0 : CutState := ⟨11,[145,6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[1057,8225]),(false,[138,1034]),(false,[274,1042,8210]),(false,[162,1058,8226]),(false,[]),(false,[140,524]),(false,[532,2068,4116]),(false,[548,2084]),(false,[2116]),(false,[336,2128]),(false,[224,2144])],0,10⟩
theorem f2436_children_r13_0_2_0_0_2_1_0 : frontier 4 4 f2436_state_r13_0_2_0_0_2_1_0 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_1_0 : cutEval 4 f2436_state_r13_0_2_0_0_2_1_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_2_0_0_2_1_0]
  rfl
def f2436_state_r13_0_2_0_0_2_1_1 : CutState := ⟨11,[1041,6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,8225]),(false,[138,1034]),(false,[146,274,8210]),(false,[162,290,1058]),(false,[]),(false,[140,524]),(false,[532,2068,4116]),(false,[548,2084]),(false,[2116]),(false,[208,336,2128]),(false,[2144])],0,10⟩
theorem f2436_children_r13_0_2_0_0_2_1_1 : frontier 4 4 f2436_state_r13_0_2_0_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_1_1 : cutEval 4 f2436_state_r13_0_2_0_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_2_0_0_2_1_1]
  rfl
def f2436_state_r13_0_2_0_0_2_1_2 : CutState := ⟨11,[8209,6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057]),(false,[138,1034]),(false,[146,274,1042]),(false,[162,290,8226]),(false,[]),(false,[524]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[352,2144])],0,10⟩
theorem f2436_children_r13_0_2_0_0_2_1_2 : frontier 4 3 f2436_state_r13_0_2_0_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_1_2 : cutEval 4 f2436_state_r13_0_2_0_0_2_1_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r13_0_2_0_0_2_1_2]
  rfl
def f2436_state_r13_0_2_0_0_2_1_3 : CutState := ⟨11,[6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r13_0_2_0_0_2_1_3 : frontier 4 1 f2436_state_r13_0_2_0_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_1_3 : cutEval 4 f2436_state_r13_0_2_0_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_0_0_2_1_3]
  rfl
def f2436_state_r13_0_2_0_0_2_1 : CutState := ⟨12,[6152,9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r13_0_2_0_0_2_1 : frontier 4 1 f2436_state_r13_0_2_0_0_2_1 = [f2436_state_r13_0_2_0_0_2_1_0, f2436_state_r13_0_2_0_0_2_1_1, f2436_state_r13_0_2_0_0_2_1_2, f2436_state_r13_0_2_0_0_2_1_3] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_1 : cutEval 4 f2436_state_r13_0_2_0_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_0_0_2_1]
  simp [f2436_done_r13_0_2_0_0_2_1_0, f2436_done_r13_0_2_0_0_2_1_1, f2436_done_r13_0_2_0_0_2_1_2, f2436_done_r13_0_2_0_0_2_1_3]
def f2436_state_r13_0_2_0_0_2_2 : CutState := ⟨12,[9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_2_0_0_2_2 : frontier 4 1 f2436_state_r13_0_2_0_0_2_2 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2_2 : cutEval 4 f2436_state_r13_0_2_0_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_0_0_2_2]
  rfl
def f2436_state_r13_0_2_0_0_2 : CutState := ⟨13,[9220,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,1042,8210]),(false,[162,290,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[532,2068,4116]),(false,[548,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],1,11⟩
theorem f2436_children_r13_0_2_0_0_2 : frontier 4 1 f2436_state_r13_0_2_0_0_2 = [f2436_state_r13_0_2_0_0_2_0, f2436_state_r13_0_2_0_0_2_1, f2436_state_r13_0_2_0_0_2_2] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_2 : cutEval 4 f2436_state_r13_0_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_0_2_0_0_2]
  simp [f2436_done_r13_0_2_0_0_2_0, f2436_done_r13_0_2_0_0_2_1, f2436_done_r13_0_2_0_0_2_2]
def f2436_state_r13_0_2_0_0_3 : CutState := ⟨13,[9232,4609,2562,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145]),(false,[161,1057,8225]),(false,[138,1034,4106]),(false,[146,274,4114]),(false,[162,290,1058,8226]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[532,2068,4116]),(false,[548]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,352,1120,8288])],1,11⟩
theorem f2436_children_r13_0_2_0_0_3 : frontier 4 4 f2436_state_r13_0_2_0_0_3 = [] := by decide +kernel
theorem f2436_done_r13_0_2_0_0_3 : cutEval 4 f2436_state_r13_0_2_0_0_3 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_0_2_0_0_3]
  rfl
end ShanDenseSearch
