import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r9_1_4_2 : CutState := ⟨15,[2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[10241,10244,10256]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r9_1_4_2 : frontier 4 4 f2436_state_r9_1_4_2 = [] := by decide +kernel
theorem f2436_done_r9_1_4_2 : cutEval 4 f2436_state_r9_1_4_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r9_1_4_2]
  rfl
def f2436_state_r9_1_4_3_0_0 : CutState := ⟨13,[9217,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248]),(false,[145,273]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_1_4_3_0_0 : frontier 4 6 f2436_state_r9_1_4_3_0_0 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_0_0 : cutEval 4 f2436_state_r9_1_4_3_0_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r9_1_4_3_0_0]
  rfl
def f2436_state_r9_1_4_3_0_1 : CutState := ⟨13,[9218,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146]),(false,[546]),(false,[194,578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r9_1_4_3_0_1 : frontier 4 1 f2436_state_r9_1_4_3_0_1 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_0_1 : cutEval 4 f2436_state_r9_1_4_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_4_3_0_1]
  rfl
def f2436_state_r9_1_4_3_0_2 : CutState := ⟨13,[9224,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r9_1_4_3_0_2 : frontier 4 5 f2436_state_r9_1_4_3_0_2 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_0_2 : cutEval 4 f2436_state_r9_1_4_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r9_1_4_3_0_2]
  rfl
def f2436_state_r9_1_4_3_0_3 : CutState := ⟨13,[9232,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248]),(false,[145,273]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146]),(false,[546]),(false,[194,578,1090,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[148,276]),(false,[]),(false,[2116,4164]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r9_1_4_3_0_3 : frontier 4 2 f2436_state_r9_1_4_3_0_3 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_0_3 : cutEval 4 f2436_state_r9_1_4_3_0_3 = false := by
  rw [← frontier_correct 4 2, f2436_children_r9_1_4_3_0_3]
  rfl
def f2436_state_r9_1_4_3_0_4 : CutState := ⟨13,[4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r9_1_4_3_0_4 : frontier 4 1 f2436_state_r9_1_4_3_0_4 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_0_4 : cutEval 4 f2436_state_r9_1_4_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_4_3_0_4]
  rfl
def f2436_state_r9_1_4_3_0 : CutState := ⟨14,[4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[10241,10244,10248]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r9_1_4_3_0 : frontier 4 1 f2436_state_r9_1_4_3_0 = [f2436_state_r9_1_4_3_0_0, f2436_state_r9_1_4_3_0_1, f2436_state_r9_1_4_3_0_2, f2436_state_r9_1_4_3_0_3, f2436_state_r9_1_4_3_0_4] := by decide +kernel
theorem f2436_done_r9_1_4_3_0 : cutEval 4 f2436_state_r9_1_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_4_3_0]
  simp [f2436_done_r9_1_4_3_0_0, f2436_done_r9_1_4_3_0_1, f2436_done_r9_1_4_3_0_2, f2436_done_r9_1_4_3_0_3, f2436_done_r9_1_4_3_0_4]
def f2436_state_r9_1_4_3_1 : CutState := ⟨14,[4640,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224]),(true,[10241,10244,10248]),(false,[145,273,1041,4113,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,578,1090,4162,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[2084]),(false,[196,324,2116,4164,8260]),(false,[208,1104]),(false,[2144])],2,11⟩
theorem f2436_children_r9_1_4_3_1 : frontier 4 1 f2436_state_r9_1_4_3_1 = [] := by decide +kernel
theorem f2436_done_r9_1_4_3_1 : cutEval 4 f2436_state_r9_1_4_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r9_1_4_3_1]
  rfl
end ShanDenseSearch
