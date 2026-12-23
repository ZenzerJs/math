import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
import F2436Rep7Block91
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r7_1_2_4_3_0_0_1 : CutState := ⟨11,[273,6145,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161]),(false,[138,522,4106]),(false,[4114]),(false,[1058,8226]),(false,[194]),(false,[140,524,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324]),(false,[2128]),(false,[1120,8288])],0,10⟩
theorem f2436_children_r7_1_2_4_3_0_0_1 : frontier 4 4 f2436_state_r7_1_2_4_3_0_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_0_1 : cutEval 4 f2436_state_r7_1_2_4_3_0_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_4_3_0_0_1]
  rfl
def f2436_state_r7_1_2_4_3_0_0_2 : CutState := ⟨11,[6145,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[161,289]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324]),(false,[2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r7_1_2_4_3_0_0_2 : frontier 4 3 f2436_state_r7_1_2_4_3_0_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_0_2 : cutEval 4 f2436_state_r7_1_2_4_3_0_0_2 = false := by
  rw [← frontier_correct 4 3, f2436_children_r7_1_2_4_3_0_0_2]
  rfl
def f2436_state_r7_1_2_4_3_0_0 : CutState := ⟨12,[6145,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324]),(false,[2128]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r7_1_2_4_3_0_0 : frontier 4 1 f2436_state_r7_1_2_4_3_0_0 = [f2436_state_r7_1_2_4_3_0_0_0, f2436_state_r7_1_2_4_3_0_0_1, f2436_state_r7_1_2_4_3_0_0_2] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_0 : cutEval 4 f2436_state_r7_1_2_4_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_3_0_0]
  simp [f2436_done_r7_1_2_4_3_0_0_0, f2436_done_r7_1_2_4_3_0_0_1, f2436_done_r7_1_2_4_3_0_0_2]
def f2436_state_r7_1_2_4_3_0_1 : CutState := ⟨12,[6152,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,8258]),(false,[140,524,1036]),(false,[2068,4116]),(false,[8228]),(false,[324,8260]),(false,[2128]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_4_3_0_1 : frontier 4 4 f2436_state_r7_1_2_4_3_0_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_1 : cutEval 4 f2436_state_r7_1_2_4_3_0_1 = false := by
  rw [← frontier_correct 4 4, f2436_children_r7_1_2_4_3_0_1]
  rfl
def f2436_state_r7_1_2_4_3_0_2 : CutState := ⟨12,[6160,9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273]),(false,[161,289,4129]),(false,[138,522,1034,4106]),(false,[]),(false,[]),(false,[194,578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[]),(false,[324,8260]),(false,[]),(false,[])],0,11⟩
theorem f2436_children_r7_1_2_4_3_0_2 : frontier 4 1 f2436_state_r7_1_2_4_3_0_2 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_2 : cutEval 4 f2436_state_r7_1_2_4_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_3_0_2]
  rfl
def f2436_state_r7_1_2_4_3_0_3 : CutState := ⟨12,[9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(false,[145,273,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_4_3_0_3 : frontier 4 1 f2436_state_r7_1_2_4_3_0_3 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0_3 : cutEval 4 f2436_state_r7_1_2_4_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_3_0_3]
  rfl
def f2436_state_r7_1_2_4_3_0 : CutState := ⟨13,[9217,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6145,6152,6160]),(false,[145,273,2065,4113]),(false,[161,289,4129]),(false,[138,522,1034,4106]),(false,[4114]),(false,[1058,8226]),(false,[194,578,1090,8258]),(false,[140,524,1036,2060,4108]),(false,[2068,4116]),(false,[8228]),(false,[324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_4_3_0 : frontier 4 1 f2436_state_r7_1_2_4_3_0 = [f2436_state_r7_1_2_4_3_0_0, f2436_state_r7_1_2_4_3_0_1, f2436_state_r7_1_2_4_3_0_2, f2436_state_r7_1_2_4_3_0_3] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_0 : cutEval 4 f2436_state_r7_1_2_4_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_3_0]
  simp [f2436_done_r7_1_2_4_3_0_0, f2436_done_r7_1_2_4_3_0_1, f2436_done_r7_1_2_4_3_0_2, f2436_done_r7_1_2_4_3_0_3]
def f2436_state_r7_1_2_4_3_1 : CutState := ⟨13,[9218,8720,2592,8456,2306,7,56,73,896,3200,12416,5376],[(true,[6152]),(false,[145,273,1041,2065,4113]),(false,[161,289,1057,4129,8225]),(false,[138,522,4106]),(false,[4114]),(false,[]),(false,[194,578,4162]),(false,[140,524,1036,2060,4108]),(false,[]),(false,[8228]),(false,[196,324,8260]),(false,[2128]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r7_1_2_4_3_1 : frontier 4 1 f2436_state_r7_1_2_4_3_1 = [] := by decide +kernel
theorem f2436_done_r7_1_2_4_3_1 : cutEval 4 f2436_state_r7_1_2_4_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r7_1_2_4_3_1]
  rfl
end ShanDenseSearch
