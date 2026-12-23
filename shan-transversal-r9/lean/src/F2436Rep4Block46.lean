import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep4Block45
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_1_2_0_2_0_2_3 : CutState := ⟨11,[6176,9217,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r4_1_2_0_2_0_2_3 : frontier 4 1 f2436_state_r4_1_2_0_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_0_2_3 : cutEval 4 f2436_state_r4_1_2_0_2_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_0_2_3]
  rfl
def f2436_state_r4_1_2_0_2_0_2 : CutState := ⟨12,[6176,9217,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[146,4114]),(false,[546,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[336,2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r4_1_2_0_2_0_2 : frontier 4 1 f2436_state_r4_1_2_0_2_0_2 = [f2436_state_r4_1_2_0_2_0_2_0, f2436_state_r4_1_2_0_2_0_2_1, f2436_state_r4_1_2_0_2_0_2_2, f2436_state_r4_1_2_0_2_0_2_3] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_0_2 : cutEval 4 f2436_state_r4_1_2_0_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_0_2]
  simp [f2436_done_r4_1_2_0_2_0_2_0, f2436_done_r4_1_2_0_2_0_2_1, f2436_done_r4_1_2_0_2_0_2_2, f2436_done_r4_1_2_0_2_0_2_3]
def f2436_state_r4_1_2_0_2_0_3 : CutState := ⟨12,[9217,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r4_1_2_0_2_0_3 : frontier 4 1 f2436_state_r4_1_2_0_2_0_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_0_3 : cutEval 4 f2436_state_r4_1_2_0_2_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_0_3]
  rfl
def f2436_state_r4_1_2_0_2_0 : CutState := ⟨13,[9217,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(false,[145,273,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r4_1_2_0_2_0 : frontier 4 1 f2436_state_r4_1_2_0_2_0 = [f2436_state_r4_1_2_0_2_0_0, f2436_state_r4_1_2_0_2_0_1, f2436_state_r4_1_2_0_2_0_2, f2436_state_r4_1_2_0_2_0_3] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_0 : cutEval 4 f2436_state_r4_1_2_0_2_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_0]
  simp [f2436_done_r4_1_2_0_2_0_0, f2436_done_r4_1_2_0_2_0_1, f2436_done_r4_1_2_0_2_0_2, f2436_done_r4_1_2_0_2_0_3]
def f2436_state_r4_1_2_0_2_1 : CutState := ⟨13,[9218,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,4106]),(false,[146,4114]),(false,[546]),(false,[194,578,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276]),(false,[8228]),(false,[]),(false,[208,336,1104,2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r4_1_2_0_2_1 : frontier 4 2 f2436_state_r4_1_2_0_2_1 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_1 : cutEval 4 f2436_state_r4_1_2_0_2_1 = false := by
  rw [← frontier_correct 4 2, f2436_children_r4_1_2_0_2_1]
  rfl
def f2436_state_r4_1_2_0_2_2 : CutState := ⟨13,[9248,8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6176]),(false,[145,273,1041,2065]),(false,[161,289,2081]),(false,[138,522,1034,4106]),(false,[146,1042]),(false,[546]),(false,[194,578,1090,4162]),(false,[524,1036,2060,4108]),(false,[276]),(false,[]),(false,[2116,4164]),(false,[336,1104]),(false,[])],1,11⟩
theorem f2436_children_r4_1_2_0_2_2 : frontier 4 1 f2436_state_r4_1_2_0_2_2 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_2 : cutEval 4 f2436_state_r4_1_2_0_2_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_2]
  rfl
def f2436_state_r4_1_2_0_2_3 : CutState := ⟨13,[8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_1_2_0_2_3 : frontier 4 1 f2436_state_r4_1_2_0_2_3 = [] := by decide +kernel
theorem f2436_done_r4_1_2_0_2_3 : cutEval 4 f2436_state_r4_1_2_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2_3]
  rfl
def f2436_state_r4_1_2_0_2 : CutState := ⟨14,[8720,4609,8456,2306,7,56,73,896,3200,12416,5376],[(true,[9217,9218,9248]),(true,[6148,6152,6160,6176]),(false,[145,273,1041,2065]),(false,[161,289,1057,2081,8225]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[546,1058,8226]),(false,[194,578,1090,4162]),(false,[140,524,1036,2060,4108]),(false,[148,276,2068,4116]),(false,[8228]),(false,[2116,4164]),(false,[208,336,1104,2128]),(false,[1120,8288])],2,11⟩
theorem f2436_children_r4_1_2_0_2 : frontier 4 1 f2436_state_r4_1_2_0_2 = [f2436_state_r4_1_2_0_2_0, f2436_state_r4_1_2_0_2_1, f2436_state_r4_1_2_0_2_2, f2436_state_r4_1_2_0_2_3] := by decide +kernel
theorem f2436_done_r4_1_2_0_2 : cutEval 4 f2436_state_r4_1_2_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_1_2_0_2]
  simp [f2436_done_r4_1_2_0_2_0, f2436_done_r4_1_2_0_2_1, f2436_done_r4_1_2_0_2_2, f2436_done_r4_1_2_0_2_3]
end ShanDenseSearch
