import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep0Block51
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r0_0_4_4_0_2_0 : CutState := ⟨12,[10242,6176,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[146,274]),(false,[546,1058]),(false,[194,322]),(false,[140,268,524,1036,2060,4108,8204]),(false,[276,2068]),(false,[]),(false,[324,8260]),(false,[208,336,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r0_0_4_4_0_2_0 : frontier 4 6 f2436_state_r0_0_4_4_0_2_0 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_2_0 : cutEval 4 f2436_state_r0_0_4_4_0_2_0 = false := by
  rw [← frontier_correct 4 6, f2436_children_r0_0_4_4_0_2_0]
  rfl
def f2436_state_r0_0_4_4_0_2_1 : CutState := ⟨12,[10244,6176,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[274,2066]),(false,[]),(false,[322,8258]),(false,[140,268,524,1036,4108]),(false,[148,276]),(false,[548,1060]),(false,[196,324]),(false,[208,336,2128]),(false,[608,1120])],0,11⟩
theorem f2436_children_r0_0_4_4_0_2_1 : frontier 4 4 f2436_state_r0_0_4_4_0_2_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_2_1 : cutEval 4 f2436_state_r0_0_4_4_0_2_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r0_0_4_4_0_2_1]
  rfl
def f2436_state_r0_0_4_4_0_2_2 : CutState := ⟨12,[10248,6176,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,4106]),(false,[146,274,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,4108]),(false,[148,276,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[336,2128]),(false,[])],0,11⟩
theorem f2436_children_r0_0_4_4_0_2_2 : frontier 4 5 f2436_state_r0_0_4_4_0_2_2 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_2_2 : cutEval 4 f2436_state_r0_0_4_4_0_2_2 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_4_4_0_2_2]
  rfl
def f2436_state_r0_0_4_4_0_2_3 : CutState := ⟨12,[6176,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r0_0_4_4_0_2_3 : frontier 4 1 f2436_state_r0_0_4_4_0_2_3 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_2_3 : cutEval 4 f2436_state_r0_0_4_4_0_2_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_4_0_2_3]
  rfl
def f2436_state_r0_0_4_4_0_2 : CutState := ⟨13,[6176,9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,545]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[208,336,2128]),(false,[608,1120])],1,11⟩
theorem f2436_children_r0_0_4_4_0_2 : frontier 4 1 f2436_state_r0_0_4_4_0_2 = [f2436_state_r0_0_4_4_0_2_0, f2436_state_r0_0_4_4_0_2_1, f2436_state_r0_0_4_4_0_2_2, f2436_state_r0_0_4_4_0_2_3] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_2 : cutEval 4 f2436_state_r0_0_4_4_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_4_0_2]
  simp [f2436_done_r0_0_4_4_0_2_0, f2436_done_r0_0_4_4_0_2_1, f2436_done_r0_0_4_4_0_2_2, f2436_done_r0_0_4_4_0_2_3]
def f2436_state_r0_0_4_4_0_3 : CutState := ⟨13,[9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_4_0_3 : frontier 4 1 f2436_state_r0_0_4_4_0_3 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_0_3 : cutEval 4 f2436_state_r0_0_4_4_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_4_0_3]
  rfl
def f2436_state_r0_0_4_4_0 : CutState := ⟨14,[9217,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6152,6160,6176]),(true,[10242,10244,10248]),(false,[145,4113]),(false,[161,545,4129]),(false,[138,266,522,1034,2058,4106,8202]),(false,[146,274,1042,2066]),(false,[546,1058]),(false,[194,322,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044,2068]),(false,[548,1060]),(false,[196,324,8260]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_4_0 : frontier 4 1 f2436_state_r0_0_4_4_0 = [f2436_state_r0_0_4_4_0_0, f2436_state_r0_0_4_4_0_1, f2436_state_r0_0_4_4_0_2, f2436_state_r0_0_4_4_0_3] := by decide +kernel
theorem f2436_done_r0_0_4_4_0 : cutEval 4 f2436_state_r0_0_4_4_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r0_0_4_4_0]
  simp [f2436_done_r0_0_4_4_0_0, f2436_done_r0_0_4_4_0_1, f2436_done_r0_0_4_4_0_2, f2436_done_r0_0_4_4_0_3]
def f2436_state_r0_0_4_4_1 : CutState := ⟨14,[9218,8720,8480,2305,7,56,73,896,3200,12416,5376],[(true,[6146,6152]),(true,[10244,10248]),(false,[145,1041,4113]),(false,[161,545,1057,4129]),(false,[138,266,522,2058,4106]),(false,[146,274,2066]),(false,[546]),(false,[194,322,2114,4162]),(false,[140,268,524,1036,2060,4108,8204]),(false,[148,276,1044]),(false,[548,1060]),(false,[324,8260]),(false,[208,336,1104,2128]),(false,[608,1120])],2,11⟩
theorem f2436_children_r0_0_4_4_1 : frontier 4 5 f2436_state_r0_0_4_4_1 = [] := by decide +kernel
theorem f2436_done_r0_0_4_4_1 : cutEval 4 f2436_state_r0_0_4_4_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r0_0_4_4_1]
  rfl
end ShanDenseSearch
