import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep2Block05
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r2_0_2_0_2_1_0 : CutState := ⟨12,[10242,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,530,1042]),(false,[162,290,546,1058]),(false,[]),(false,[140,524]),(false,[276,2068]),(false,[292,2084]),(false,[2116]),(false,[208,336,2128]),(false,[224,352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_2_1_0 : frontier 4 1 f2436_state_r2_0_2_0_2_1_0 = [f2436_state_r2_0_2_0_2_1_0_0, f2436_state_r2_0_2_0_2_1_0_1, f2436_state_r2_0_2_0_2_1_0_2, f2436_state_r2_0_2_0_2_1_0_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_0 : cutEval 4 f2436_state_r2_0_2_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2_1_0]
  simp [f2436_done_r2_0_2_0_2_1_0_0, f2436_done_r2_0_2_0_2_1_0_1, f2436_done_r2_0_2_0_2_1_0_2, f2436_done_r2_0_2_0_2_1_0_3]
def f2436_state_r2_0_2_0_2_1_1 : CutState := ⟨12,[10256,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,530,1042]),(false,[290,8226]),(false,[]),(false,[140,524]),(false,[148,276,532,4116]),(false,[292,2084]),(false,[196,2116,4164]),(false,[208,336]),(false,[352,2144])],0,11⟩
theorem f2436_children_r2_0_2_0_2_1_1 : frontier 4 5 f2436_state_r2_0_2_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_1 : cutEval 4 f2436_state_r2_0_2_0_2_1_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_2_0_2_1_1]
  rfl
def f2436_state_r2_0_2_0_2_1_2 : CutState := ⟨12,[10272,6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057]),(false,[138,522,1034]),(false,[274,8210]),(false,[162,290,546,1058]),(false,[]),(false,[140,524]),(false,[276,2068]),(false,[164,292,548,4132]),(false,[196,2116,4164]),(false,[336,2128]),(false,[224,352])],0,11⟩
theorem f2436_children_r2_0_2_0_2_1_2 : frontier 4 5 f2436_state_r2_0_2_0_2_1_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_2 : cutEval 4 f2436_state_r2_0_2_0_2_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r2_0_2_0_2_1_2]
  rfl
def f2436_state_r2_0_2_0_2_1_3 : CutState := ⟨12,[6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,524]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_0_2_1_3 : frontier 4 1 f2436_state_r2_0_2_0_2_1_3 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1_3 : cutEval 4 f2436_state_r2_0_2_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2_1_3]
  rfl
def f2436_state_r2_0_2_0_2_1 : CutState := ⟨13,[6152,9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,524]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,2128]),(false,[224,352,2144])],1,11⟩
theorem f2436_children_r2_0_2_0_2_1 : frontier 4 1 f2436_state_r2_0_2_0_2_1 = [f2436_state_r2_0_2_0_2_1_0, f2436_state_r2_0_2_0_2_1_1, f2436_state_r2_0_2_0_2_1_2, f2436_state_r2_0_2_0_2_1_3] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_1 : cutEval 4 f2436_state_r2_0_2_0_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2_1]
  simp [f2436_done_r2_0_2_0_2_1_0, f2436_done_r2_0_2_0_2_1_1, f2436_done_r2_0_2_0_2_1_2, f2436_done_r2_0_2_0_2_1_3]
def f2436_state_r2_0_2_0_2_2 : CutState := ⟨13,[9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_2_2 : frontier 4 1 f2436_state_r2_0_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_2_2 : cutEval 4 f2436_state_r2_0_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2_2]
  rfl
def f2436_state_r2_0_2_0_2 : CutState := ⟨14,[9220,4609,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(true,[10242,10256,10272]),(false,[145,1041,8209]),(false,[161,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,274,530,1042,8210]),(false,[162,290,546,1058,8226]),(false,[]),(false,[140,524,2060,4108]),(false,[148,276,532,2068,4116]),(false,[164,292,548,2084,4132]),(false,[196,2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,352,1120,2144,8288])],2,11⟩
theorem f2436_children_r2_0_2_0_2 : frontier 4 1 f2436_state_r2_0_2_0_2 = [f2436_state_r2_0_2_0_2_0, f2436_state_r2_0_2_0_2_1, f2436_state_r2_0_2_0_2_2] := by decide +kernel
theorem f2436_done_r2_0_2_0_2 : cutEval 4 f2436_state_r2_0_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r2_0_2_0_2]
  simp [f2436_done_r2_0_2_0_2_0, f2436_done_r2_0_2_0_2_1, f2436_done_r2_0_2_0_2_2]
def f2436_state_r2_0_2_0_3_0_0 : CutState := ⟨12,[10242,6160,9232,4609,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145]),(false,[161,1057,8225]),(false,[138,522,1034,4106]),(false,[146,274,530]),(false,[162,290]),(false,[194,4162]),(false,[140,524,1036,2060,4108]),(false,[276]),(false,[]),(false,[2116]),(false,[208,336]),(false,[352])],0,11⟩
theorem f2436_children_r2_0_2_0_3_0_0 : frontier 4 4 f2436_state_r2_0_2_0_3_0_0 = [] := by decide +kernel
theorem f2436_done_r2_0_2_0_3_0_0 : cutEval 4 f2436_state_r2_0_2_0_3_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r2_0_2_0_3_0_0]
  rfl
end ShanDenseSearch
