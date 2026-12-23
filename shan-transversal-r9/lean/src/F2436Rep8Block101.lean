import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block100
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_2_1_3_1 : CutState := ⟨12,[10272,9232,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[289,1057,4129]),(false,[138,1034,8202]),(false,[]),(false,[546,1058]),(false,[578]),(false,[140,268,1036,2060]),(false,[276,2068]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r8_1_0_2_1_3_1 : frontier 4 4 f2436_state_r8_1_0_2_1_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_3_1 : cutEval 4 f2436_state_r8_1_0_2_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_2_1_3_1]
  rfl
def f2436_state_r8_1_0_2_1_3_2 : CutState := ⟨12,[9232,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_1_0_2_1_3_2 : frontier 4 1 f2436_state_r8_1_0_2_1_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_3_2 : cutEval 4 f2436_state_r8_1_0_2_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_3_2]
  rfl
def f2436_state_r8_1_0_2_1_3 : CutState := ⟨13,[9232,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,273,4113]),(false,[289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[208,592,2128,4176]),(false,[608,1120])],1,11⟩
theorem f2436_children_r8_1_0_2_1_3 : frontier 4 1 f2436_state_r8_1_0_2_1_3 = [f2436_state_r8_1_0_2_1_3_0, f2436_state_r8_1_0_2_1_3_1, f2436_state_r8_1_0_2_1_3_2] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_3 : cutEval 4 f2436_state_r8_1_0_2_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_3]
  simp [f2436_done_r8_1_0_2_1_3_0, f2436_done_r8_1_0_2_1_3_1, f2436_done_r8_1_0_2_1_3_2]
def f2436_state_r8_1_0_2_1_4_0 : CutState := ⟨12,[10248,9248,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,1034]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[]),(false,[2144])],0,11⟩
theorem f2436_children_r8_1_0_2_1_4_0 : frontier 4 4 f2436_state_r8_1_0_2_1_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_4_0 : cutEval 4 f2436_state_r8_1_0_2_1_4_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_2_1_4_0]
  rfl
def f2436_state_r8_1_0_2_1_4_1 : CutState := ⟨12,[10256,9248,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530,1042]),(false,[]),(false,[578]),(false,[140,268,1036,2060]),(false,[276]),(false,[292,2084]),(false,[2116,4164]),(false,[592,1104]),(false,[2144])],0,11⟩
theorem f2436_children_r8_1_0_2_1_4_1 : frontier 4 4 f2436_state_r8_1_0_2_1_4_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_4_1 : cutEval 4 f2436_state_r8_1_0_2_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_2_1_4_1]
  rfl
def f2436_state_r8_1_0_2_1_4_2 : CutState := ⟨12,[9248,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_2_1_4_2 : frontier 4 1 f2436_state_r8_1_0_2_1_4_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_4_2 : cutEval 4 f2436_state_r8_1_0_2_1_4_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_4_2]
  rfl
def f2436_state_r8_1_0_2_1_4 : CutState := ⟨13,[9248,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256]),(false,[273,1041,4113,8209]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546]),(false,[578]),(false,[140,268,1036,2060]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[592,1104]),(false,[224,608,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_2_1_4 : frontier 4 1 f2436_state_r8_1_0_2_1_4 = [f2436_state_r8_1_0_2_1_4_0, f2436_state_r8_1_0_2_1_4_1, f2436_state_r8_1_0_2_1_4_2] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_4 : cutEval 4 f2436_state_r8_1_0_2_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_4]
  simp [f2436_done_r8_1_0_2_1_4_0, f2436_done_r8_1_0_2_1_4_1, f2436_done_r8_1_0_2_1_4_2]
def f2436_state_r8_1_0_2_1_5 : CutState := ⟨13,[8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r8_1_0_2_1_5 : frontier 4 1 f2436_state_r8_1_0_2_1_5 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_5 : cutEval 4 f2436_state_r8_1_0_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_5]
  rfl
end ShanDenseSearch
