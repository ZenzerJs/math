import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep6Block47
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r6_1_2_1_3 : CutState := ⟨14,[9232,8706,2568,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6160]),(true,[10241,10244,10272]),(false,[145,273,529,2065,4113]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,4114]),(false,[162,1058]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608])],2,11⟩
theorem f2436_children_r6_1_2_1_3 : frontier 4 2 f2436_state_r6_1_2_1_3 = [] := by decide +kernel
theorem f2436_done_r6_1_2_1_3 : cutEval 4 f2436_state_r6_1_2_1_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_1_2_1_3]
  rfl
def f2436_state_r6_1_2_1_4 : CutState := ⟨14,[9248,8706,2568,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6176]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,2081,4129]),(false,[138,1034,4106]),(false,[146,1042]),(false,[162,4130]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[]),(false,[8260]),(false,[592]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r6_1_2_1_4 : frontier 4 2 f2436_state_r6_1_2_1_4 = [] := by decide +kernel
theorem f2436_done_r6_1_2_1_4 : cutEval 4 f2436_state_r6_1_2_1_4 = false := by
  rw [← frontier_correct 4 2, f2436_children_r6_1_2_1_4]
  rfl
def f2436_state_r6_1_2_1_5 : CutState := ⟨14,[8706,2568,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6148,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_2_1_5 : frontier 4 1 f2436_state_r6_1_2_1_5 = [] := by decide +kernel
theorem f2436_done_r6_1_2_1_5 : cutEval 4 f2436_state_r6_1_2_1_5 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_1_5]
  rfl
def f2436_state_r6_1_2_1 : CutState := ⟨15,[8706,2568,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9220,9224,9232,9248]),(true,[6145,6148,6160,6176]),(true,[10241,10244,10256,10272]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,289,545,1057,2081,4129,8225]),(false,[138,1034,4106]),(false,[146,1042,4114]),(false,[162,1058,4130]),(false,[194,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[8212]),(false,[8228]),(false,[8260]),(false,[592,2128,4176]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r6_1_2_1 : frontier 4 1 f2436_state_r6_1_2_1 = [f2436_state_r6_1_2_1_0, f2436_state_r6_1_2_1_1, f2436_state_r6_1_2_1_2, f2436_state_r6_1_2_1_3, f2436_state_r6_1_2_1_4, f2436_state_r6_1_2_1_5] := by decide +kernel
theorem f2436_done_r6_1_2_1 : cutEval 4 f2436_state_r6_1_2_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_1]
  simp [f2436_done_r6_1_2_1_0, f2436_done_r6_1_2_1_1, f2436_done_r6_1_2_1_2, f2436_done_r6_1_2_1_3, f2436_done_r6_1_2_1_4, f2436_done_r6_1_2_1_5]
def f2436_state_r6_1_2_2_0_0_0 : CutState := ⟨12,[10256,6145,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530,1042]),(false,[8226]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,4116]),(false,[292,2084]),(false,[324]),(false,[592,4176]),(false,[2144])],0,11⟩
theorem f2436_children_r6_1_2_2_0_0_0 : frontier 4 4 f2436_state_r6_1_2_2_0_0_0 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_0_0 : cutEval 4 f2436_state_r6_1_2_2_0_0_0 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_2_2_0_0_0]
  rfl
def f2436_state_r6_1_2_2_0_0_1 : CutState := ⟨12,[10272,6145,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[8210]),(false,[546,1058]),(false,[]),(false,[140,268,1036,4108]),(false,[276,2068]),(false,[164,292,4132]),(false,[324]),(false,[2128]),(false,[608,4192])],0,11⟩
theorem f2436_children_r6_1_2_2_0_0_1 : frontier 4 4 f2436_state_r6_1_2_2_0_0_1 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_0_1 : cutEval 4 f2436_state_r6_1_2_2_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r6_1_2_2_0_0_1]
  rfl
def f2436_state_r6_1_2_2_0_0_2 : CutState := ⟨12,[6145,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,529]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[592,2128,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_2_2_0_0_2 : frontier 4 1 f2436_state_r6_1_2_2_0_0_2 = [] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_0_2 : cutEval 4 f2436_state_r6_1_2_2_0_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_0_0_2]
  rfl
def f2436_state_r6_1_2_2_0_0 : CutState := ⟨13,[6145,9217,8708,2568,2306,7,56,73,896,3200,12416,5376],[(true,[10256,10272]),(false,[145,273,529]),(false,[161,289,545]),(false,[138,1034,4106,8202]),(false,[530,1042,8210]),(false,[546,1058,8226]),(false,[]),(false,[140,268,1036,4108]),(false,[148,276,2068,4116]),(false,[164,292,2084,4132]),(false,[324]),(false,[592,2128,4176]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r6_1_2_2_0_0 : frontier 4 1 f2436_state_r6_1_2_2_0_0 = [f2436_state_r6_1_2_2_0_0_0, f2436_state_r6_1_2_2_0_0_1, f2436_state_r6_1_2_2_0_0_2] := by decide +kernel
theorem f2436_done_r6_1_2_2_0_0 : cutEval 4 f2436_state_r6_1_2_2_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r6_1_2_2_0_0]
  simp [f2436_done_r6_1_2_2_0_0_0, f2436_done_r6_1_2_2_0_0_1, f2436_done_r6_1_2_2_0_0_2]
end ShanDenseSearch
