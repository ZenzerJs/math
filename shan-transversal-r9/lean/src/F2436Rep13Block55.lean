import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r13_1_4_1 : CutState := ⟨15,[2564,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6152,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,4130]),(false,[578,4162]),(false,[140,268,1036,4108,8204]),(false,[148,276,8212]),(false,[164,4132]),(false,[196,324,4164,8260]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],3,11⟩
theorem f2436_children_r13_1_4_1 : frontier 4 4 f2436_state_r13_1_4_1 = [] := by decide +kernel
theorem f2436_done_r13_1_4_1 : cutEval 4 f2436_state_r13_1_4_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r13_1_4_1]
  rfl
def f2436_state_r13_1_4_2 : CutState := ⟨15,[2568,8480,2306,7,56,73,896,3200,12416,5376],[(true,[4609,4640]),(true,[9217,9218,9220,9224,9232]),(true,[6145,6148,6160,6176]),(false,[145,273,529,1041,2065,4113,8209]),(false,[161,545,1057,2081,4129]),(false,[138,1034,4106,8202]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162,8258]),(false,[140,268,1036,4108,8204]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[196,324,2116,4164,8260]),(false,[2128]),(false,[608,2144,4192])],3,11⟩
theorem f2436_children_r13_1_4_2 : frontier 4 6 f2436_state_r13_1_4_2 = [] := by decide +kernel
theorem f2436_done_r13_1_4_2 : cutEval 4 f2436_state_r13_1_4_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r13_1_4_2]
  rfl
def f2436_state_r13_1_4_3_0_0 : CutState := ⟨13,[9217,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6176]),(false,[145,273]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r13_1_4_3_0_0 : frontier 4 5 f2436_state_r13_1_4_3_0_0 = [] := by decide +kernel
theorem f2436_done_r13_1_4_3_0_0 : cutEval 4 f2436_state_r13_1_4_3_0_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_1_4_3_0_0]
  rfl
def f2436_state_r13_1_4_3_0_1 : CutState := ⟨13,[9218,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146]),(false,[546]),(false,[194,578,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[]),(false,[]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],1,11⟩
theorem f2436_children_r13_1_4_3_0_1 : frontier 4 1 f2436_state_r13_1_4_3_0_1 = [] := by decide +kernel
theorem f2436_done_r13_1_4_3_0_1 : cutEval 4 f2436_state_r13_1_4_3_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_4_3_0_1]
  rfl
def f2436_state_r13_1_4_3_0_2 : CutState := ⟨13,[9224,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,2060,4108]),(false,[276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608])],1,11⟩
theorem f2436_children_r13_1_4_3_0_2 : frontier 4 5 f2436_state_r13_1_4_3_0_2 = [] := by decide +kernel
theorem f2436_done_r13_1_4_3_0_2 : cutEval 4 f2436_state_r13_1_4_3_0_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r13_1_4_3_0_2]
  rfl
def f2436_state_r13_1_4_3_0_3 : CutState := ⟨13,[9232,4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[]),(false,[145,273]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146]),(false,[546]),(false,[194,578,1090,4162]),(false,[268,524,1036,2060,4108,8204]),(false,[148,276]),(false,[]),(false,[2116,4164]),(false,[208,336]),(false,[608])],1,11⟩
theorem f2436_children_r13_1_4_3_0_3 : frontier 4 1 f2436_state_r13_1_4_3_0_3 = [] := by decide +kernel
theorem f2436_done_r13_1_4_3_0_3 : cutEval 4 f2436_state_r13_1_4_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_4_3_0_3]
  rfl
def f2436_state_r13_1_4_3_0_4 : CutState := ⟨13,[4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6176]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_1_4_3_0_4 : frontier 4 1 f2436_state_r13_1_4_3_0_4 = [] := by decide +kernel
theorem f2436_done_r13_1_4_3_0_4 : cutEval 4 f2436_state_r13_1_4_3_0_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_4_3_0_4]
  rfl
def f2436_state_r13_1_4_3_0 : CutState := ⟨14,[4609,2576,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6148,6152,6176]),(false,[145,273,1041,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042,8210]),(false,[546,4130]),(false,[194,578,1090,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,8212]),(false,[2084,4132]),(false,[2116,4164]),(false,[208,336,1104,8272]),(false,[608,2144,4192])],2,11⟩
theorem f2436_children_r13_1_4_3_0 : frontier 4 1 f2436_state_r13_1_4_3_0 = [f2436_state_r13_1_4_3_0_0, f2436_state_r13_1_4_3_0_1, f2436_state_r13_1_4_3_0_2, f2436_state_r13_1_4_3_0_3, f2436_state_r13_1_4_3_0_4] := by decide +kernel
theorem f2436_done_r13_1_4_3_0 : cutEval 4 f2436_state_r13_1_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r13_1_4_3_0]
  simp [f2436_done_r13_1_4_3_0_0, f2436_done_r13_1_4_3_0_1, f2436_done_r13_1_4_3_0_2, f2436_done_r13_1_4_3_0_3, f2436_done_r13_1_4_3_0_4]
end ShanDenseSearch
