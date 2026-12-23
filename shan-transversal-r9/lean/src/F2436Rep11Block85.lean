import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep11Block84
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r11_1_4_2_0_1_1 : CutState := ⟨12,[9218,8708,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,4108]),(false,[148,276]),(false,[164]),(false,[]),(false,[2128]),(false,[608,2144,4192])],0,11⟩
theorem f2436_children_r11_1_4_2_0_1_1 : frontier 4 1 f2436_state_r11_1_4_2_0_1_1 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_1_1 : cutEval 4 f2436_state_r11_1_4_2_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0_1_1]
  rfl
def f2436_state_r11_1_4_2_0_1_2 : CutState := ⟨12,[9224,8708,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,4108]),(false,[276,2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[]),(false,[608])],0,11⟩
theorem f2436_children_r11_1_4_2_0_1_2 : frontier 4 5 f2436_state_r11_1_4_2_0_1_2 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_1_2 : cutEval 4 f2436_state_r11_1_4_2_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r11_1_4_2_0_1_2]
  rfl
def f2436_state_r11_1_4_2_0_1_3 : CutState := ⟨12,[9232,8708,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[578,1090]),(false,[268,1036,4108]),(false,[148,276,2068]),(false,[]),(false,[2116,4164]),(false,[2128]),(false,[608])],0,11⟩
theorem f2436_children_r11_1_4_2_0_1_3 : frontier 4 1 f2436_state_r11_1_4_2_0_1_3 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_1_3 : cutEval 4 f2436_state_r11_1_4_2_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0_1_3]
  rfl
def f2436_state_r11_1_4_2_0_1_4 : CutState := ⟨12,[8708,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_1_4_2_0_1_4 : frontier 4 1 f2436_state_r11_1_4_2_0_1_4 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_1_4 : cutEval 4 f2436_state_r11_1_4_2_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0_1_4]
  rfl
def f2436_state_r11_1_4_2_0_1 : CutState := ⟨13,[8708,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r11_1_4_2_0_1 : frontier 4 1 f2436_state_r11_1_4_2_0_1 = [f2436_state_r11_1_4_2_0_1_0, f2436_state_r11_1_4_2_0_1_1, f2436_state_r11_1_4_2_0_1_2, f2436_state_r11_1_4_2_0_1_3, f2436_state_r11_1_4_2_0_1_4] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_1 : cutEval 4 f2436_state_r11_1_4_2_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0_1]
  simp [f2436_done_r11_1_4_2_0_1_0, f2436_done_r11_1_4_2_0_1_1, f2436_done_r11_1_4_2_0_1_2, f2436_done_r11_1_4_2_0_1_3, f2436_done_r11_1_4_2_0_1_4]
def f2436_state_r11_1_4_2_0_2 : CutState := ⟨13,[8720,4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224]),(false,[145,273,1041,2065]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,1042]),(false,[546,1058]),(false,[194,578,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068]),(false,[]),(false,[2116,4164]),(false,[2128]),(false,[608])],1,11⟩
theorem f2436_children_r11_1_4_2_0_2 : frontier 4 2 f2436_state_r11_1_4_2_0_2 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_2 : cutEval 4 f2436_state_r11_1_4_2_0_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r11_1_4_2_0_2]
  rfl
def f2436_state_r11_1_4_2_0_3 : CutState := ⟨13,[4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_1_4_2_0_3 : frontier 4 1 f2436_state_r11_1_4_2_0_3 = [] := by decide +kernel
theorem f2436_done_r11_1_4_2_0_3 : cutEval 4 f2436_state_r11_1_4_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0_3]
  rfl
def f2436_state_r11_1_4_2_0 : CutState := ⟨14,[4609,2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[8706,8708,8720]),(true,[9217,9218,9224,9232]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[2128]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r11_1_4_2_0 : frontier 4 1 f2436_state_r11_1_4_2_0 = [f2436_state_r11_1_4_2_0_0, f2436_state_r11_1_4_2_0_1, f2436_state_r11_1_4_2_0_2, f2436_state_r11_1_4_2_0_3] := by decide +kernel
theorem f2436_done_r11_1_4_2_0 : cutEval 4 f2436_state_r11_1_4_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r11_1_4_2_0]
  simp [f2436_done_r11_1_4_2_0_0, f2436_done_r11_1_4_2_0_1, f2436_done_r11_1_4_2_0_2, f2436_done_r11_1_4_2_0_3]
end ShanDenseSearch
