import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block78
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_2_0_1_2_1_4 : CutState := ⟨11,[10272,6160,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,1057]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r3_1_2_0_1_2_1_4 : frontier 4 3 f2436_state_r3_1_2_0_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_2_1_4 : cutEval 4 f2436_state_r3_1_2_0_1_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_2_0_1_2_1_4]
  rfl
def f2436_state_r3_1_2_0_1_2_1 : CutState := ⟨12,[10272,6160,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[276]),(false,[164,292,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[352])],0,11⟩
theorem f2436_children_r3_1_2_0_1_2_1 : frontier 4 1 f2436_state_r3_1_2_0_1_2_1 = [f2436_state_r3_1_2_0_1_2_1_0, f2436_state_r3_1_2_0_1_2_1_1, f2436_state_r3_1_2_0_1_2_1_2, f2436_state_r3_1_2_0_1_2_1_3, f2436_state_r3_1_2_0_1_2_1_4] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_2_1 : cutEval 4 f2436_state_r3_1_2_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_0_1_2_1]
  simp [f2436_done_r3_1_2_0_1_2_1_0, f2436_done_r3_1_2_0_1_2_1_1, f2436_done_r3_1_2_0_1_2_1_2, f2436_done_r3_1_2_0_1_2_1_3, f2436_done_r3_1_2_0_1_2_1_4]
def f2436_state_r3_1_2_0_1_2_2 : CutState := ⟨12,[6160,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[148,276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_1_2_0_1_2_2 : frontier 4 1 f2436_state_r3_1_2_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_2_2 : cutEval 4 f2436_state_r3_1_2_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_0_1_2_2]
  rfl
def f2436_state_r3_1_2_0_1_2 : CutState := ⟨13,[6160,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,1041,8209]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[530,8210]),(false,[546]),(false,[578,1090]),(false,[140,1036,2060,4108]),(false,[148,276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[352,2144])],1,11⟩
theorem f2436_children_r3_1_2_0_1_2 : frontier 4 1 f2436_state_r3_1_2_0_1_2 = [f2436_state_r3_1_2_0_1_2_0, f2436_state_r3_1_2_0_1_2_1, f2436_state_r3_1_2_0_1_2_2] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_2 : cutEval 4 f2436_state_r3_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_2_0_1_2]
  simp [f2436_done_r3_1_2_0_1_2_0, f2436_done_r3_1_2_0_1_2_1, f2436_done_r3_1_2_0_1_2_2]
def f2436_state_r3_1_2_0_1_3_0 : CutState := ⟨12,[10241,6176,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289,1057]),(false,[138,522,1034,4106]),(false,[530]),(false,[546,8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[164,292]),(false,[2116]),(false,[336,2128]),(false,[224,352,1120,8288])],0,11⟩
theorem f2436_children_r3_1_2_0_1_3_0 : frontier 4 4 f2436_state_r3_1_2_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_3_0 : cutEval 4 f2436_state_r3_1_2_0_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_0_1_3_0]
  rfl
def f2436_state_r3_1_2_0_1_3_1_0 : CutState := ⟨11,[145,10256,6176,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[289,1057,8225]),(false,[138,522,4106]),(false,[530]),(false,[8226]),(false,[]),(false,[140,1036,2060,4108]),(false,[276,4116]),(false,[292]),(false,[2116,4164]),(false,[336]),(false,[352,8288])],0,10⟩
theorem f2436_children_r3_1_2_0_1_3_1_0 : frontier 4 3 f2436_state_r3_1_2_0_1_3_1_0 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_3_1_0 : cutEval 4 f2436_state_r3_1_2_0_1_3_1_0 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_2_0_1_3_1_0]
  rfl
def f2436_state_r3_1_2_0_1_3_1_1 : CutState := ⟨11,[273,10256,6176,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,8225]),(false,[522]),(false,[530]),(false,[8226]),(false,[578]),(false,[140,1036,2060,4108]),(false,[148,4116]),(false,[292]),(false,[2116,4164]),(false,[]),(false,[352,8288])],0,10⟩
theorem f2436_children_r3_1_2_0_1_3_1_1 : frontier 4 3 f2436_state_r3_1_2_0_1_3_1_1 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_3_1_1 : cutEval 4 f2436_state_r3_1_2_0_1_3_1_1 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_2_0_1_3_1_1]
  rfl
def f2436_state_r3_1_2_0_1_3_1_2 : CutState := ⟨11,[1041,10256,6176,8708,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289,8225]),(false,[522,1034,4106]),(false,[530]),(false,[8226]),(false,[1090]),(false,[140,1036,2060,4108]),(false,[148,276,4116]),(false,[292]),(false,[2116,4164]),(false,[336]),(false,[352,8288])],0,10⟩
theorem f2436_children_r3_1_2_0_1_3_1_2 : frontier 4 4 f2436_state_r3_1_2_0_1_3_1_2 = [] := by decide +kernel
theorem f2436_done_r3_1_2_0_1_3_1_2 : cutEval 4 f2436_state_r3_1_2_0_1_3_1_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r3_1_2_0_1_3_1_2]
  rfl
end ShanDenseSearch
