import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block99
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_0_2_1_0_3 : CutState := ⟨12,[9217,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_2_1_0_3 : frontier 4 1 f2436_state_r8_1_0_2_1_0_3 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_0_3 : cutEval 4 f2436_state_r8_1_0_2_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_0_3]
  rfl
def f2436_state_r8_1_0_2_1_0 : CutState := ⟨13,[9217,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,4113]),(false,[161,289,4129]),(false,[138,1034,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036,2060]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[]),(false,[592,1104,2128,4176]),(false,[608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_2_1_0 : frontier 4 1 f2436_state_r8_1_0_2_1_0 = [f2436_state_r8_1_0_2_1_0_0, f2436_state_r8_1_0_2_1_0_1, f2436_state_r8_1_0_2_1_0_2, f2436_state_r8_1_0_2_1_0_3] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_0 : cutEval 4 f2436_state_r8_1_0_2_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_0]
  simp [f2436_done_r8_1_0_2_1_0_0, f2436_done_r8_1_0_2_1_0_1, f2436_done_r8_1_0_2_1_0_2, f2436_done_r8_1_0_2_1_0_3]
def f2436_state_r8_1_0_2_1_1 : CutState := ⟨13,[9218,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530]),(false,[546]),(false,[578]),(false,[140,268,1036,2060]),(false,[148,276]),(false,[164,292]),(false,[]),(false,[208,592,1104,2128,4176]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r8_1_0_2_1_1 : frontier 4 4 f2436_state_r8_1_0_2_1_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_1 : cutEval 4 f2436_state_r8_1_0_2_1_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_2_1_1]
  rfl
def f2436_state_r8_1_0_2_1_2_0 : CutState := ⟨12,[10256,9224,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530,1042]),(false,[8226]),(false,[578]),(false,[140,268,2060]),(false,[148,276,4116]),(false,[292,2084]),(false,[2116,4164]),(false,[208,592,1104]),(false,[])],0,11⟩
theorem f2436_children_r8_1_0_2_1_2_0 : frontier 4 5 f2436_state_r8_1_0_2_1_2_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_2_0 : cutEval 4 f2436_state_r8_1_0_2_1_2_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_2_1_2_0]
  rfl
def f2436_state_r8_1_0_2_1_2_1 : CutState := ⟨12,[10272,9224,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129]),(false,[138]),(false,[8210]),(false,[546,1058]),(false,[578]),(false,[140,268,2060]),(false,[276,2068]),(false,[164,292,4132]),(false,[2116,4164]),(false,[]),(false,[224,608,1120])],0,11⟩
theorem f2436_children_r8_1_0_2_1_2_1 : frontier 4 5 f2436_state_r8_1_0_2_1_2_1 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_2_1 : cutEval 4 f2436_state_r8_1_0_2_1_2_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_0_2_1_2_1]
  rfl
def f2436_state_r8_1_0_2_1_2_2 : CutState := ⟨12,[9224,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_1_0_2_1_2_2 : frontier 4 1 f2436_state_r8_1_0_2_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_2_2 : cutEval 4 f2436_state_r8_1_0_2_1_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_2_2]
  rfl
def f2436_state_r8_1_0_2_1_2 : CutState := ⟨13,[9224,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,1041,4113,8209]),(false,[161,289,1057,4129,8225]),(false,[138]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,2060]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[2116,4164]),(false,[208,592,1104]),(false,[224,608,1120])],1,11⟩
theorem f2436_children_r8_1_0_2_1_2 : frontier 4 1 f2436_state_r8_1_0_2_1_2 = [f2436_state_r8_1_0_2_1_2_0, f2436_state_r8_1_0_2_1_2_1, f2436_state_r8_1_0_2_1_2_2] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_2 : cutEval 4 f2436_state_r8_1_0_2_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_0_2_1_2]
  simp [f2436_done_r8_1_0_2_1_2_0, f2436_done_r8_1_0_2_1_2_1, f2436_done_r8_1_0_2_1_2_2]
def f2436_state_r8_1_0_2_1_3_0 : CutState := ⟨12,[10248,9232,8708,4616,2561,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,4113]),(false,[289,1057,4129,8225]),(false,[138,1034]),(false,[530]),(false,[546,1058,8226]),(false,[578]),(false,[140,268,1036]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r8_1_0_2_1_3_0 : frontier 4 4 f2436_state_r8_1_0_2_1_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_0_2_1_3_0 : cutEval 4 f2436_state_r8_1_0_2_1_3_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_0_2_1_3_0]
  rfl
end ShanDenseSearch
