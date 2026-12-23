import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block58
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_4_0_1_0_3 : CutState := ⟨12,[9217,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_4_0_1_0_3 : frontier 4 1 f2436_state_r4_1_4_0_1_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_0_3 : cutEval 4 f2436_state_r4_1_4_0_1_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1_0_3]
  rfl
def f2436_state_r4_1_4_0_1_0 : CutState := ⟨13,[9217,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,273,2065]),(false,[161,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_4_0_1_0 : frontier 4 1 f2436_state_r4_1_4_0_1_0 = [f2436_state_r4_1_4_0_1_0_0, f2436_state_r4_1_4_0_1_0_1, f2436_state_r4_1_4_0_1_0_2, f2436_state_r4_1_4_0_1_0_3] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_0 : cutEval 4 f2436_state_r4_1_4_0_1_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1_0]
  simp [f2436_done_r4_1_4_0_1_0_0, f2436_done_r4_1_4_0_1_0_1, f2436_done_r4_1_4_0_1_0_2, f2436_done_r4_1_4_0_1_0_3]
def f2436_state_r4_1_4_0_1_1 : CutState := ⟨13,[9218,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[]),(false,[546]),(false,[578]),(false,[140,268,1036,2060,4108]),(false,[148,276]),(false,[164]),(false,[]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],1,11⟩
theorem f2436_children_r4_1_4_0_1_1 : frontier 4 1 f2436_state_r4_1_4_0_1_1 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_1 : cutEval 4 f2436_state_r4_1_4_0_1_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1_1]
  rfl
def f2436_state_r4_1_4_0_1_2 : CutState := ⟨13,[9224,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,4106]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,2060,4108]),(false,[276,2068]),(false,[2084,4132]),(false,[2116,4164]),(false,[336,1104,8272]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_1_4_0_1_2 : frontier 4 5 f2436_state_r4_1_4_0_1_2 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_2 : cutEval 4 f2436_state_r4_1_4_0_1_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_1_4_0_1_2]
  rfl
def f2436_state_r4_1_4_0_1_3 : CutState := ⟨13,[9232,8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6160]),(false,[145,273,2065]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[546,1058]),(false,[578,1090]),(false,[268,1036,2060,4108]),(false,[148,276,2068]),(false,[]),(false,[2116,4164]),(false,[208,336,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_1_4_0_1_3 : frontier 4 1 f2436_state_r4_1_4_0_1_3 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_3 : cutEval 4 f2436_state_r4_1_4_0_1_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1_3]
  rfl
def f2436_state_r4_1_4_0_1_4 : CutState := ⟨13,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_4_0_1_4 : frontier 4 1 f2436_state_r4_1_4_0_1_4 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_1_4 : cutEval 4 f2436_state_r4_1_4_0_1_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1_4]
  rfl
def f2436_state_r4_1_4_0_1 : CutState := ⟨14,[8708,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9224,9232]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[1042,8210]),(false,[546,1058]),(false,[578,1090]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[208,336,1104,2128,8272]),(false,[224,608,1120,2144,4192])],2,11⟩
theorem f2436_children_r4_1_4_0_1 : frontier 4 1 f2436_state_r4_1_4_0_1 = [f2436_state_r4_1_4_0_1_0, f2436_state_r4_1_4_0_1_1, f2436_state_r4_1_4_0_1_2, f2436_state_r4_1_4_0_1_3, f2436_state_r4_1_4_0_1_4] := by decide +kernel
theorem f2436_done_r4_1_4_0_1 : cutEval 4 f2436_state_r4_1_4_0_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_4_0_1]
  simp [f2436_done_r4_1_4_0_1_0, f2436_done_r4_1_4_0_1_1, f2436_done_r4_1_4_0_1_2, f2436_done_r4_1_4_0_1_3, f2436_done_r4_1_4_0_1_4]
def f2436_state_r4_1_4_0_2 : CutState := ⟨14,[8712,4609,8480,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9232]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065,8209]),(false,[161,1057,2081]),(false,[138,1034,4106]),(false,[146,1042,8210]),(false,[162,546,1058,4130]),(false,[194,578,1090,4162]),(false,[140,268,1036,2060,4108]),(false,[148,276,2068,8212]),(false,[164,2084,4132]),(false,[2116,4164]),(false,[1104,8272]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_1_4_0_2 : frontier 4 6 f2436_state_r4_1_4_0_2 = [] := by decide +kernel
theorem f2436_done_r4_1_4_0_2 : cutEval 4 f2436_state_r4_1_4_0_2 = false := by
  rw [← frontier_correct 4 6, f2436_children_r4_1_4_0_2]
  rfl
end ShanDenseSearch
