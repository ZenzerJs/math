import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep3Block96
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_4_0_1_2_1_3 : CutState := ⟨11,[8209,10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,522,1034,4106]),(false,[]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336]),(false,[2144])],0,10⟩
theorem f2436_children_r3_1_4_0_1_2_1_3 : frontier 4 3 f2436_state_r3_1_4_0_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1_3 : cutEval 4 f2436_state_r3_1_4_0_1_2_1_3 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_4_0_1_2_1_3]
  rfl
def f2436_state_r3_1_4_0_1_2_1_4 : CutState := ⟨11,[10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[161,1057,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_4_0_1_2_1_4 : frontier 4 3 f2436_state_r3_1_4_0_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1_4 : cutEval 4 f2436_state_r3_1_4_0_1_2_1_4 = false := by
  rw [← frontier_correct 4 3, f2436_children_r3_1_4_0_1_2_1_4]
  rfl
def f2436_state_r3_1_4_0_1_2_1 : CutState := ⟨12,[10248,6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[336,8272]),(false,[2144])],0,11⟩
theorem f2436_children_r3_1_4_0_1_2_1 : frontier 4 1 f2436_state_r3_1_4_0_1_2_1 = [f2436_state_r3_1_4_0_1_2_1_0, f2436_state_r3_1_4_0_1_2_1_1, f2436_state_r3_1_4_0_1_2_1_2, f2436_state_r3_1_4_0_1_2_1_3, f2436_state_r3_1_4_0_1_2_1_4] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_1 : cutEval 4 f2436_state_r3_1_4_0_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_2_1]
  simp [f2436_done_r3_1_4_0_1_2_1_0, f2436_done_r3_1_4_0_1_2_1_1, f2436_done_r3_1_4_0_1_2_1_2, f2436_done_r3_1_4_0_1_2_1_3, f2436_done_r3_1_4_0_1_2_1_4]
def f2436_state_r3_1_4_0_1_2_2 : CutState := ⟨12,[6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_1_4_0_1_2_2 : frontier 4 1 f2436_state_r3_1_4_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2_2 : cutEval 4 f2436_state_r3_1_4_0_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_2_2]
  rfl
def f2436_state_r3_1_4_0_1_2 : CutState := ⟨13,[6160,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[8210]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r3_1_4_0_1_2 : frontier 4 1 f2436_state_r3_1_4_0_1_2 = [f2436_state_r3_1_4_0_1_2_0, f2436_state_r3_1_4_0_1_2_1, f2436_state_r3_1_4_0_1_2_2] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_2 : cutEval 4 f2436_state_r3_1_4_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_2]
  simp [f2436_done_r3_1_4_0_1_2_0, f2436_done_r3_1_4_0_1_2_1, f2436_done_r3_1_4_0_1_2_2]
def f2436_state_r3_1_4_0_1_3 : CutState := ⟨13,[6176,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164]),(false,[2116,4164]),(false,[208,336,2128]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r3_1_4_0_1_3 : frontier 4 2 f2436_state_r3_1_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_3 : cutEval 4 f2436_state_r3_1_4_0_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_4_0_1_3]
  rfl
def f2436_state_r3_1_4_0_1_4 : CutState := ⟨13,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_4_0_1_4 : frontier 4 1 f2436_state_r3_1_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r3_1_4_0_1_4 : cutEval 4 f2436_state_r3_1_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1_4]
  rfl
def f2436_state_r3_1_4_0_1 : CutState := ⟨14,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(true,[10241,10248,10256]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r3_1_4_0_1 : frontier 4 1 f2436_state_r3_1_4_0_1 = [f2436_state_r3_1_4_0_1_0, f2436_state_r3_1_4_0_1_1, f2436_state_r3_1_4_0_1_2, f2436_state_r3_1_4_0_1_3, f2436_state_r3_1_4_0_1_4] := by decide +kernel
theorem f2436_done_r3_1_4_0_1 : cutEval 4 f2436_state_r3_1_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_4_0_1]
  simp [f2436_done_r3_1_4_0_1_0, f2436_done_r3_1_4_0_1_1, f2436_done_r3_1_4_0_1_2, f2436_done_r3_1_4_0_1_3, f2436_done_r3_1_4_0_1_4]
end ShanDenseSearch
