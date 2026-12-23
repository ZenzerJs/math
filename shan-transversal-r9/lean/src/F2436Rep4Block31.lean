import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r4_0_4_0_3_1 : CutState := ⟨13,[9218,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044]),(false,[548,1060]),(false,[]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_4_0_3_1 : frontier 4 5 f2436_state_r4_0_4_0_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_1 : cutEval 4 f2436_state_r4_0_4_0_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_4_0_3_1]
  rfl
def f2436_state_r4_0_4_0_3_2 : CutState := ⟨13,[9220,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6148,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042]),(false,[546,1058]),(false,[]),(false,[140,268,524,2060,4108]),(false,[148,276,2068]),(false,[548]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_4_0_3_2 : frontier 4 5 f2436_state_r4_0_4_0_3_2 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_2 : cutEval 4 f2436_state_r4_0_4_0_3_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_4_0_3_2]
  rfl
def f2436_state_r4_0_4_0_3_3_0 : CutState := ⟨12,[6146,9224,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042]),(false,[546,1058]),(false,[194]),(false,[140,268,524,2060,4108]),(false,[276,2068]),(false,[548]),(false,[196,2116,4164]),(false,[208,336,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_4_0_3_3_0 : frontier 4 5 f2436_state_r4_0_4_0_3_3_0 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_3_0 : cutEval 4 f2436_state_r4_0_4_0_3_3_0 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_4_0_3_3_0]
  rfl
def f2436_state_r4_0_4_0_3_3_1 : CutState := ⟨12,[6148,9224,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[274,2066]),(false,[546]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044]),(false,[548,1060]),(false,[196]),(false,[208,336,1104]),(false,[608,1120])],0,11⟩
theorem f2436_children_r4_0_4_0_3_3_1 : frontier 4 5 f2436_state_r4_0_4_0_3_3_1 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_3_1 : cutEval 4 f2436_state_r4_0_4_0_3_3_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r4_0_4_0_3_3_1]
  rfl
def f2436_state_r4_0_4_0_3_3_2 : CutState := ⟨12,[6152,9224,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[336]),(false,[])],0,11⟩
theorem f2436_children_r4_0_4_0_3_3_2 : frontier 4 4 f2436_state_r4_0_4_0_3_3_2 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_3_2 : cutEval 4 f2436_state_r4_0_4_0_3_3_2 = false := by
  rw [← frontier_correct 4 4, f2436_children_r4_0_4_0_3_3_2]
  rfl
def f2436_state_r4_0_4_0_3_3_3 : CutState := ⟨12,[9224,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,336,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_4_0_3_3_3 : frontier 4 1 f2436_state_r4_0_4_0_3_3_3 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_3_3 : cutEval 4 f2436_state_r4_0_4_0_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0_3_3_3]
  rfl
def f2436_state_r4_0_4_0_3_3 : CutState := ⟨13,[9224,8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,2058,4106]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,2060,4108]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,336,1104]),(false,[608,1120])],1,11⟩
theorem f2436_children_r4_0_4_0_3_3 : frontier 4 1 f2436_state_r4_0_4_0_3_3 = [f2436_state_r4_0_4_0_3_3_0, f2436_state_r4_0_4_0_3_3_1, f2436_state_r4_0_4_0_3_3_2, f2436_state_r4_0_4_0_3_3_3] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_3 : cutEval 4 f2436_state_r4_0_4_0_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0_3_3]
  simp [f2436_done_r4_0_4_0_3_3_0, f2436_done_r4_0_4_0_3_3_1, f2436_done_r4_0_4_0_3_3_2, f2436_done_r4_0_4_0_3_3_3]
def f2436_state_r4_0_4_0_3_4 : CutState := ⟨13,[8720,4609,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6148,6152,6160,6176]),(false,[145,1041]),(false,[161,1057]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,2116,4164]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r4_0_4_0_3_4 : frontier 4 1 f2436_state_r4_0_4_0_3_4 = [] := by decide +kernel
theorem f2436_done_r4_0_4_0_3_4 : cutEval 4 f2436_state_r4_0_4_0_3_4 = false := by
  rw [← frontier_correct 4 1, f2436_children_r4_0_4_0_3_4]
  rfl
end ShanDenseSearch
