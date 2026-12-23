import ShanDenseFanoU3W6
import ShanDenseFanoU3W9SnapshotSupport
namespace ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def f2436_state_r3_1_0_3_3_0_0 : CutState := ⟨12,[10244,6145,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[8226]),(false,[]),(false,[140,268,524,1036,4108]),(false,[4116]),(false,[]),(false,[196,324]),(false,[208,1104,2128,4176]),(false,[1120,8288])],0,11⟩
theorem f2436_children_r3_1_0_3_3_0_0 : frontier 4 1 f2436_state_r3_1_0_3_3_0_0 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_0_0 : cutEval 4 f2436_state_r3_1_0_3_3_0_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_0_0]
  rfl
def f2436_state_r3_1_0_3_3_0_1 : CutState := ⟨12,[10248,6145,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194]),(false,[140,268,524,1036,4108]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116]),(false,[2128]),(false,[8288])],0,11⟩
theorem f2436_children_r3_1_0_3_3_0_1 : frontier 4 5 f2436_state_r3_1_0_3_3_0_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_0_1 : cutEval 4 f2436_state_r3_1_0_3_3_0_1 = false := by
  rw [← frontier_correct 4 5, f2436_children_r3_1_0_3_3_0_1]
  rfl
def f2436_state_r3_1_0_3_3_0_2 : CutState := ⟨12,[10272,6145,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[]),(false,[1058]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068]),(false,[]),(false,[196,324,2116]),(false,[2128]),(false,[1120])],0,11⟩
theorem f2436_children_r3_1_0_3_3_0_2 : frontier 4 1 f2436_state_r3_1_0_3_3_0_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_0_2 : cutEval 4 f2436_state_r3_1_0_3_3_0_2 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_0_2]
  rfl
def f2436_state_r3_1_0_3_3_0_3 : CutState := ⟨12,[6145,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116]),(false,[208,1104,2128,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_3_0_3 : frontier 4 1 f2436_state_r3_1_0_3_3_0_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_0_3 : cutEval 4 f2436_state_r3_1_0_3_3_0_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_0_3]
  rfl
def f2436_state_r3_1_0_3_3_0 : CutState := ⟨13,[6145,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057]),(false,[138,522,1034,4106,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194]),(false,[140,268,524,1036,2060,4108,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116]),(false,[208,1104,2128,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_3_0 : frontier 4 1 f2436_state_r3_1_0_3_3_0 = [f2436_state_r3_1_0_3_3_0_0, f2436_state_r3_1_0_3_3_0_1, f2436_state_r3_1_0_3_3_0_2, f2436_state_r3_1_0_3_3_0_3] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_0 : cutEval 4 f2436_state_r3_1_0_3_3_0 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_0]
  simp [f2436_done_r3_1_0_3_3_0_0, f2436_done_r3_1_0_3_3_0_1, f2436_done_r3_1_0_3_3_0_2, f2436_done_r3_1_0_3_3_0_3]
def f2436_state_r3_1_0_3_3_1 : CutState := ⟨13,[6148,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10248,10272]),(false,[145,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,4114]),(false,[]),(false,[]),(false,[140,268,524,1036,8204]),(false,[]),(false,[8228]),(false,[196,324,8260]),(false,[208,1104,2128,4176]),(false,[1120,8288])],1,11⟩
theorem f2436_children_r3_1_0_3_3_1 : frontier 4 1 f2436_state_r3_1_0_3_3_1 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_1 : cutEval 4 f2436_state_r3_1_0_3_3_1 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_1]
  rfl
def f2436_state_r3_1_0_3_3_2 : CutState := ⟨13,[6152,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10272]),(false,[145,1041,2065,4113]),(false,[161,1057,2081]),(false,[138,522,1034,8202]),(false,[146,1042,4114]),(false,[1058,8226]),(false,[194,1090,8258]),(false,[140,268,524,1036,8204]),(false,[2068,4116]),(false,[8228]),(false,[196,324,2116,8260]),(false,[208,2128,4176]),(false,[])],1,11⟩
theorem f2436_children_r3_1_0_3_3_2 : frontier 4 2 f2436_state_r3_1_0_3_3_2 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_2 : cutEval 4 f2436_state_r3_1_0_3_3_2 = false := by
  rw [← frontier_correct 4 2, f2436_children_r3_1_0_3_3_2]
  rfl
def f2436_state_r3_1_0_3_3_3 : CutState := ⟨13,[6160,8720,4640,8449,2306,7,56,73,896,3200,12416,5376],[(true,[10244,10248,10272]),(false,[145,1041]),(false,[161,1057,2081]),(false,[138,522,1034,4106,8202]),(false,[146,1042]),(false,[]),(false,[194,1090,8258]),(false,[140,268,524,1036,2060,4108,8204]),(false,[]),(false,[]),(false,[196,324,2116,8260]),(false,[208,1104]),(false,[])],1,11⟩
theorem f2436_children_r3_1_0_3_3_3 : frontier 4 1 f2436_state_r3_1_0_3_3_3 = [] := by decide +kernel
theorem f2436_done_r3_1_0_3_3_3 : cutEval 4 f2436_state_r3_1_0_3_3_3 = false := by
  rw [← frontier_correct 4 1, f2436_children_r3_1_0_3_3_3]
  rfl
end ShanDenseSearch
