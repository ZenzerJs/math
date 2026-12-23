import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep8Block115
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r8_1_2_0_1_2_2 : CutState := ⟨12,[10272,9224,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057]),(false,[138,4106]),(false,[8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,4108]),(false,[276,2068]),(false,[292,4132]),(false,[2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_2_0_1_2_2 : frontier 4 5 f2436_state_r8_1_2_0_1_2_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_2_2 : cutEval 4 f2436_state_r8_1_2_0_1_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_2_0_1_2_2]
  rfl
def f2436_state_r8_1_2_0_1_2_3 : CutState := ⟨12,[9224,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_0_1_2_3 : frontier 4 1 f2436_state_r8_1_2_0_1_2_3 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_2_3 : cutEval 4 f2436_state_r8_1_2_0_1_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_0_1_2_3]
  rfl
def f2436_state_r8_1_2_0_1_2 : CutState := ⟨13,[9224,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10256,10272]),(false,[145,273,1041,2065,8209]),(false,[161,289,1057,2081,8225]),(false,[138,4106]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[578,1090]),(false,[140,268,4108]),(false,[276,2068,4116]),(false,[292,2084,4132]),(false,[2116,4164]),(false,[592]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_0_1_2 : frontier 4 1 f2436_state_r8_1_2_0_1_2 = [f2436_state_r8_1_2_0_1_2_0, f2436_state_r8_1_2_0_1_2_1, f2436_state_r8_1_2_0_1_2_2, f2436_state_r8_1_2_0_1_2_3] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_2 : cutEval 4 f2436_state_r8_1_2_0_1_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_0_1_2]
  simp [f2436_done_r8_1_2_0_1_2_0, f2436_done_r8_1_2_0_1_2_1, f2436_done_r8_1_2_0_1_2_2, f2436_done_r8_1_2_0_1_2_3]
def f2436_state_r8_1_2_0_1_3_0 : CutState := ⟨12,[10241,9232,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,1057]),(false,[138,1034,4106,8202]),(false,[530]),(false,[546,1058,8226]),(false,[]),(false,[268,1036,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116]),(false,[592,2128,4176]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_2_0_1_3_0 : frontier 4 5 f2436_state_r8_1_2_0_1_3_0 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_3_0 : cutEval 4 f2436_state_r8_1_2_0_1_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_2_0_1_3_0]
  rfl
def f2436_state_r8_1_2_0_1_3_1 : CutState := ⟨12,[10272,9232,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057]),(false,[138,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[578,1090]),(false,[268,1036,4108]),(false,[276,2068]),(false,[292]),(false,[2116,4164]),(false,[2128]),(false,[608])],0,11⟩
theorem f2436_children_r8_1_2_0_1_3_1 : frontier 4 4 f2436_state_r8_1_2_0_1_3_1 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_3_1 : cutEval 4 f2436_state_r8_1_2_0_1_3_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r8_1_2_0_1_3_1]
  rfl
def f2436_state_r8_1_2_0_1_3_2 : CutState := ⟨12,[9232,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106,8202]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090]),(false,[268,1036,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_0_1_3_2 : frontier 4 1 f2436_state_r8_1_2_0_1_3_2 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_3_2 : cutEval 4 f2436_state_r8_1_2_0_1_3_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_0_1_3_2]
  rfl
def f2436_state_r8_1_2_0_1_3 : CutState := ⟨13,[9232,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10272]),(false,[145,273,2065]),(false,[161,289,1057,2081,8225]),(false,[138,1034,4106,8202]),(false,[530]),(false,[546,1058,8226]),(false,[578,1090]),(false,[268,1036,4108]),(false,[148,276,2068,4116]),(false,[292]),(false,[2116,4164]),(false,[592,2128,4176]),(false,[608])],1,11⟩
theorem f2436_children_r8_1_2_0_1_3 : frontier 4 1 f2436_state_r8_1_2_0_1_3 = [f2436_state_r8_1_2_0_1_3_0, f2436_state_r8_1_2_0_1_3_1, f2436_state_r8_1_2_0_1_3_2] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_3 : cutEval 4 f2436_state_r8_1_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r8_1_2_0_1_3]
  simp [f2436_done_r8_1_2_0_1_3_0, f2436_done_r8_1_2_0_1_3_1, f2436_done_r8_1_2_0_1_3_2]
def f2436_state_r8_1_2_0_1_4_0 : CutState := ⟨12,[10241,9248,8708,4609,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041]),(false,[161,289]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546]),(false,[]),(false,[268,1036,4108]),(false,[276]),(false,[164,292,2084,4132]),(false,[2116]),(false,[592]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r8_1_2_0_1_4_0 : frontier 4 5 f2436_state_r8_1_2_0_1_4_0 = [] := by decide +kernel
theorem f2436_done_r8_1_2_0_1_4_0 : cutEval 4 f2436_state_r8_1_2_0_1_4_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r8_1_2_0_1_4_0]
  rfl
end ShanDenseSearch
