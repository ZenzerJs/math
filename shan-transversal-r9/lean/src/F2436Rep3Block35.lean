import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block33
import F2436Rep3Block34
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_0_2_2_2_3_0_3 : CutState := ⟨11,[10242,6176,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[161,545,1057,8225]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_2_2_3_0_3 : frontier 4 2 f2436_state_r3_0_2_2_2_3_0_3 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_3_0_3 : cutEval 4 f2436_state_r3_0_2_2_2_3_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_0_2_2_2_3_0_3]
  rfl
def f2436_state_r3_0_2_2_2_3_0 : CutState := ⟨12,[10242,6176,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546,1058]),(false,[4162]),(false,[140,1036,2060]),(false,[276,2068]),(false,[8228]),(false,[324,2116,8260]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_2_2_3_0 : frontier 4 1 f2436_state_r3_0_2_2_2_3_0 = [f2436_state_r3_0_2_2_2_3_0_0, f2436_state_r3_0_2_2_2_3_0_1, f2436_state_r3_0_2_2_2_3_0_2, f2436_state_r3_0_2_2_2_3_0_3] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_3_0 : cutEval 4 f2436_state_r3_0_2_2_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_2_3_0]
  simp [f2436_done_r3_0_2_2_2_3_0_0, f2436_done_r3_0_2_2_2_3_0_1, f2436_done_r3_0_2_2_2_3_0_2, f2436_done_r3_0_2_2_2_3_0_3]
def f2436_state_r3_0_2_2_2_3_1 : CutState := ⟨12,[10244,6176,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[2066]),(false,[]),(false,[2114]),(false,[140,1036]),(false,[148,276]),(false,[1060]),(false,[196,324]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_0_2_2_2_3_1 : frontier 4 4 f2436_state_r3_0_2_2_2_3_1 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_3_1 : cutEval 4 f2436_state_r3_0_2_2_2_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_0_2_2_2_3_1]
  rfl
def f2436_state_r3_0_2_2_2_3_2 : CutState := ⟨12,[6176,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[336,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_2_2_3_2 : frontier 4 1 f2436_state_r3_0_2_2_2_3_2 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_3_2 : cutEval 4 f2436_state_r3_0_2_2_2_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_2_3_2]
  rfl
def f2436_state_r3_0_2_2_2_3 : CutState := ⟨13,[6176,8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244]),(false,[145,1041,4113]),(false,[161,545,1057,8225]),(false,[138,522,1034,2058,4106]),(false,[146,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[336,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_0_2_2_2_3 : frontier 4 1 f2436_state_r3_0_2_2_2_3 = [f2436_state_r3_0_2_2_2_3_0, f2436_state_r3_0_2_2_2_3_1, f2436_state_r3_0_2_2_2_3_2] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_3 : cutEval 4 f2436_state_r3_0_2_2_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_2_3]
  simp [f2436_done_r3_0_2_2_2_3_0, f2436_done_r3_0_2_2_2_3_1, f2436_done_r3_0_2_2_2_3_2]
def f2436_state_r3_0_2_2_2_4 : CutState := ⟨13,[8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_2_2_4 : frontier 4 1 f2436_state_r3_0_2_2_2_4 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_2_4 : cutEval 4 f2436_state_r3_0_2_2_2_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_2_4]
  rfl
def f2436_state_r3_0_2_2_2 : CutState := ⟨14,[8720,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152,6160,6176]),(true,[10242,10244,10272]),(false,[145,1041,4113]),(false,[161,545,1057,4129,8225]),(false,[138,522,1034,2058,4106]),(false,[146,1042,2066,4114]),(false,[546,1058]),(false,[2114,4162]),(false,[140,1036,2060]),(false,[148,276,1044,2068]),(false,[1060,8228]),(false,[196,324,2116,8260]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r3_0_2_2_2 : frontier 4 1 f2436_state_r3_0_2_2_2 = [f2436_state_r3_0_2_2_2_0, f2436_state_r3_0_2_2_2_1, f2436_state_r3_0_2_2_2_2, f2436_state_r3_0_2_2_2_3, f2436_state_r3_0_2_2_2_4] := by decide +kernel
theorem f2436_done_r3_0_2_2_2 : cutEval 4 f2436_state_r3_0_2_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_2]
  simp [f2436_done_r3_0_2_2_2_0, f2436_done_r3_0_2_2_2_1, f2436_done_r3_0_2_2_2_2, f2436_done_r3_0_2_2_2_3, f2436_done_r3_0_2_2_2_4]
def f2436_state_r3_0_2_2_3_0 : CutState := ⟨13,[6146,8736,4612,8456,2305,7,56,73,896,3200,12416,5376],[(true,[10244,10256]),(false,[145,529,1041,4113,8209]),(false,[161,1057,4129]),(false,[138,522,1034]),(false,[530,1042]),(false,[162,1058]),(false,[]),(false,[140,1036,2060]),(false,[]),(false,[164,292,2084]),(false,[196,324,2116]),(false,[1104,8272]),(false,[224,352,1120,2144])],1,11⟩
theorem f2436_children_r3_0_2_2_3_0 : frontier 4 1 f2436_state_r3_0_2_2_3_0 = [] := by decide +kernel
theorem f2436_done_r3_0_2_2_3_0 : cutEval 4 f2436_state_r3_0_2_2_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_0_2_2_3_0]
  rfl
end ShanDenseSearch
